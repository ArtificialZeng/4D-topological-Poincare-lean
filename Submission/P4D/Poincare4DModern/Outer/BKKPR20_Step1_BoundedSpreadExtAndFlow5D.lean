import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_BoundedSpreadLayers5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Cap extensions for bounded-spread Morse cobordisms

The cap formulas extend the height and radius to the boundaryless product manifold.
The closed height band between the caps retains the compact radius exhaustion of the
original capped cylinder.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer.BoundedSpreadAssembly

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

section CapFunctions

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Extend the radius constantly along each exterior product fibre. -/
def rExt (S : BoundedSpreadPure23Data5D hU D eU δ) (z : CappedExt U) : ℝ :=
  if h0 : z.val.2 ≤ 0 then
    S.r_sm (cappedBottom U z.val.1)
  else if h1 : z.val.2 < 1 then
    S.r_sm (CappedExt.iotaIntInv U z ⟨lt_of_not_ge h0, h1⟩).1
  else
    S.r_sm (cappedTop U ⟨z.val.1, CappedExt.mem_U_of_one_le (le_of_not_gt h1)⟩)

/-- Smooth extension `F_ext : CappedExt U → ℝ` of `S.F_self`. -/
def FExt (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) (z : CappedExt U) : ℝ :=
  if h0 : z.val.2 ≤ 0 then
    collarOsc z.val.2 (C.β (S.r_sm (cappedBottom U z.val.1)))
  else if h1 : z.val.2 < 1 then
    S.F_self (CappedExt.iotaIntInv U z ⟨lt_of_not_ge h0, h1⟩).1
  else
    collarOsc z.val.2 (C.β (S.r_sm (cappedTop U ⟨z.val.1, CappedExt.mem_U_of_one_le (le_of_not_gt h1)⟩)))

lemma rExt_iotaInt (S : BoundedSpreadPure23Data5D hU D eU δ) (w : CappedInterior U) :
    rExt S (CappedExt.iotaInt U w) = S.r_sm w.1 := by
  unfold rExt
  have h0 : ¬ (CappedExt.iotaInt U w).val.2 ≤ 0 := not_le.mpr w.2.1
  have h1 : (CappedExt.iotaInt U w).val.2 < 1 := w.2.2
  rw [dite_eq_right h0, dite_eq_left h1]
  exact congrArg S.r_sm (congrArg Subtype.val (CappedExt.iotaIntInv_iotaInt U w))

lemma FExt_iotaInt (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) (w : CappedInterior U) :
    FExt S C (CappedExt.iotaInt U w) = S.F_self w.1 := by
  unfold FExt
  have h0 : ¬ (CappedExt.iotaInt U w).val.2 ≤ 0 := not_le.mpr w.2.1
  have h1 : (CappedExt.iotaInt U w).val.2 < 1 := w.2.2
  rw [dite_eq_right h0, dite_eq_left h1]
  exact congrArg S.F_self (congrArg Subtype.val (CappedExt.iotaIntInv_iotaInt U w))

/-- Open interior, bottom-collar, and top-collar cover of `CappedExt U`. -/
private def extBot (S : BoundedSpreadPure23Data5D hU D eU δ) (C : BoundedSpreadPure23Collar5D S) :
    Set (CappedExt U) :=
  {z | z.val.2 ≤ 0} ∪ {z | ∃ h : 0 < z.val.2 ∧ z.val.2 < 1, (CappedExt.iotaIntInv U z h).1 ∈ C.V₀}

private def extTop (S : BoundedSpreadPure23Data5D hU D eU δ) (C : BoundedSpreadPure23Collar5D S) :
    Set (CappedExt U) :=
  {z | 1 ≤ z.val.2} ∪ {z | ∃ h : 0 < z.val.2 ∧ z.val.2 < 1, (CappedExt.iotaIntInv U z h).1 ∈ C.V₁}

private lemma isOpen_extBot (S : BoundedSpreadPure23Data5D hU D eU δ) (C : BoundedSpreadPure23Collar5D S) :
    IsOpen (extBot S C) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  by_cases hneg : z.val.2 < 0
  · exact Filter.mem_of_superset ((isOpen_lt (CappedExt.continuous_snd U) continuous_const).mem_nhds hneg)
      fun w (hw : w.val.2 < 0) => Or.inl hw.le
  · push Not at hneg
    have hlt1 : z.val.2 < 1 := by
      rcases hz with h0 | ⟨h, _⟩
      · have h0' : z.val.2 ≤ 0 := h0; linarith
      · exact h.2
    let W_lo : Set (CappedExt U) := {w | w.val.2 < 1}
    have hWlo_open : IsOpen W_lo := isOpen_lt (CappedExt.continuous_snd U) continuous_const
    let clamp : W_lo → CappedCylinder U := fun w =>
      ⟨(w.1.val.1, ⟨max w.1.val.2 0, le_max_right _ _, max_le w.2.le zero_le_one⟩),
        Or.inl (Subtype.mk_lt_mk.mpr (max_lt w.2 zero_lt_one))⟩
    have hclamp_cont : Continuous clamp :=
      (((CappedExt.continuous_fst U).comp continuous_subtype_val).prodMk
        ((((CappedExt.continuous_snd U).comp continuous_subtype_val).max continuous_const).subtype_mk _)).subtype_mk _
    have hz_V₀ : clamp ⟨z, hlt1⟩ ∈ C.V₀ := by
      rcases eq_or_lt_of_le hneg with h0 | hpos
      · have heq : clamp ⟨z, hlt1⟩ = cappedBottom U z.val.1 := by
          refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
          change max z.val.2 0 = 0; rw [← h0, max_self]
        rw [heq]; exact C.hM₀_V₀ ⟨z.val.1, rfl⟩
      · rcases hz with hle | ⟨h, hmem⟩
        · have hle' : z.val.2 ≤ 0 := hle; linarith
        · have heq : clamp ⟨z, hlt1⟩ = (CappedExt.iotaIntInv U z h).1 := by
            refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
            change max z.val.2 0 = z.val.2; exact max_eq_left hpos.le
          rwa [heq]
    let O : Set (CappedExt U) := Subtype.val '' (clamp ⁻¹' C.V₀)
    have hO_open : IsOpen O :=
      hWlo_open.isOpenMap_subtype_val _ (C.hV₀_open.preimage hclamp_cont)
    refine Filter.mem_of_superset (hO_open.mem_nhds ⟨⟨z, hlt1⟩, hz_V₀, rfl⟩) ?_
    rintro w ⟨⟨w', hw'lt⟩, hw'V₀, rfl⟩
    by_cases hw0 : w'.val.2 ≤ 0
    · exact Or.inl hw0
    · push Not at hw0
      refine Or.inr ⟨⟨hw0, hw'lt⟩, ?_⟩
      have heq : (CappedExt.iotaIntInv U w' ⟨hw0, hw'lt⟩).1 = clamp ⟨w', hw'lt⟩ := by
        refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
        change w'.val.2 = max w'.val.2 0; exact (max_eq_left hw0.le).symm
      rw [heq]; exact hw'V₀

private lemma isOpen_extTop (S : BoundedSpreadPure23Data5D hU D eU δ) (C : BoundedSpreadPure23Collar5D S) :
    IsOpen (extTop S C) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  by_cases hgt1 : 1 < z.val.2
  · exact Filter.mem_of_superset ((isOpen_lt continuous_const (CappedExt.continuous_snd U)).mem_nhds hgt1)
      fun w (hw : 1 < w.val.2) => Or.inl hw.le
  · push Not at hgt1
    have hpos : 0 < z.val.2 ∧ z.val.1 ∈ U := by
      rcases hz with h1 | ⟨h, hmem⟩
      · have h1' : 1 ≤ z.val.2 := h1; exact ⟨by linarith, CappedExt.mem_U_of_one_le h1'⟩
      · exact ⟨h.1, (C.hV₁_sub hmem).2⟩
    let W_hi : Set (CappedExt U) := {w | 0 < w.val.2 ∧ w.val.1 ∈ U}
    have hWhi_open : IsOpen W_hi :=
      (isOpen_lt continuous_const (CappedExt.continuous_snd U)).inter (hU.preimage (CappedExt.continuous_fst U))
    let clamp : W_hi → CappedCylinder U := fun w =>
      ⟨(w.1.val.1, ⟨min w.1.val.2 1, le_min w.2.1.le zero_le_one, min_le_right _ _⟩), Or.inr w.2.2⟩
    have hclamp_cont : Continuous clamp :=
      (((CappedExt.continuous_fst U).comp continuous_subtype_val).prodMk
        ((((CappedExt.continuous_snd U).comp continuous_subtype_val).min continuous_const).subtype_mk _)).subtype_mk _
    have hz_V₁ : clamp ⟨z, hpos⟩ ∈ C.V₁ := by
      rcases eq_or_lt_of_le hgt1 with h1 | hlt
      · have heq : clamp ⟨z, hpos⟩ = cappedTop U ⟨z.val.1, hpos.2⟩ := by
          refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
          change min z.val.2 1 = 1; rw [h1, min_self]
        rw [heq]; exact C.hM₁_V₁ ⟨⟨z.val.1, hpos.2⟩, rfl⟩
      · rcases hz with hge | ⟨h, hmem⟩
        · have hge' : 1 ≤ z.val.2 := hge; linarith
        · have heq : clamp ⟨z, hpos⟩ = (CappedExt.iotaIntInv U z h).1 := by
            refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
            change min z.val.2 1 = z.val.2; exact min_eq_left hlt.le
          rwa [heq]
    let O : Set (CappedExt U) := Subtype.val '' (clamp ⁻¹' C.V₁)
    have hO_open : IsOpen O :=
      hWhi_open.isOpenMap_subtype_val _ (C.hV₁_open.preimage hclamp_cont)
    refine Filter.mem_of_superset (hO_open.mem_nhds ⟨⟨z, hpos⟩, hz_V₁, rfl⟩) ?_
    rintro w ⟨⟨w', hw'hi⟩, hw'V₁, rfl⟩
    by_cases hw1 : 1 ≤ w'.val.2
    · exact Or.inl hw1
    · push Not at hw1
      refine Or.inr ⟨⟨hw'hi.1, hw1⟩, ?_⟩
      have heq : (CappedExt.iotaIntInv U w' ⟨hw'hi.1, hw1⟩).1 = clamp ⟨w', hw'hi⟩ := by
        refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
        change w'.val.2 = min w'.val.2 1; exact (min_eq_left hw1.le).symm
      rw [heq]; exact hw'V₁

private lemma extBot_eq (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) {z : CappedExt U} (hz : z ∈ extBot S C) :
    rExt S z = S.r_sm (cappedBottom U z.val.1) ∧
    FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedBottom U z.val.1))) := by
  rcases hz with h0 | ⟨h, hV₀⟩
  · have h0' : z.val.2 ≤ 0 := h0
    exact ⟨by unfold rExt; rw [dite_eq_left h0'], by unfold FExt; rw [dite_eq_left h0']⟩
  · have hr : rExt S z = S.r_sm (cappedBottom U z.val.1) := by
      unfold rExt; rw [dite_eq_right (not_le.mpr h.1), dite_eq_left h.2]
      exact C.hr_bot_indep _ hV₀
    refine ⟨hr, ?_⟩
    unfold FExt; rw [dite_eq_right (not_le.mpr h.1), dite_eq_left h.2]
    rw [C.hF_collar _ (Or.inl hV₀), C.hr_bot_indep _ hV₀]; rfl

private lemma extTop_mem_U (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) {z : CappedExt U} (hz : z ∈ extTop S C) :
    z.val.1 ∈ U := by
  rcases hz with h1 | ⟨_, hV₁⟩
  · exact CappedExt.mem_U_of_one_le h1
  · exact (C.hV₁_sub hV₁).2

private lemma extTop_eq (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) {z : CappedExt U} (hz : z ∈ extTop S C) :
    rExt S z = S.r_sm (cappedTop U ⟨z.val.1, extTop_mem_U S C hz⟩) ∧
    FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedTop U ⟨z.val.1, extTop_mem_U S C hz⟩))) := by
  rcases hz with h1 | ⟨h, hV₁⟩
  · have h1' : 1 ≤ z.val.2 := h1
    exact ⟨by unfold rExt; rw [dite_eq_right (by linarith), dite_eq_right (not_lt.mpr h1')],
           by unfold FExt; rw [dite_eq_right (by linarith), dite_eq_right (not_lt.mpr h1')]⟩
  · have hu : z.val.1 ∈ U := extTop_mem_U S C (Or.inr ⟨h, hV₁⟩)
    have hr : rExt S z = S.r_sm (cappedTop U ⟨z.val.1, hu⟩) := by
      unfold rExt; rw [dite_eq_right (not_le.mpr h.1), dite_eq_left h.2]
      exact C.hr_top_indep _ hV₁ hu
    refine ⟨hr, ?_⟩
    unfold FExt; rw [dite_eq_right (not_le.mpr h.1), dite_eq_left h.2]
    rw [C.hF_collar _ (Or.inr hV₁), C.hr_top_indep _ hV₁ hu]; rfl

lemma contMDiff_rExt_and_FExt (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) :
    let _ := CappedExt.chartedSpace hU
    let _ := CappedExt.isManifold hU
    ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (rExt S) ∧
    ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (FExt S C) := by
  intro _ _
  have hcolOsc_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => collarOsc p.1 p.2) := by
    unfold collarOsc
    exact ((contDiff_const.mul (contDiff_fst.add
      (((contDiff_const.mul contDiff_fst).mul (contDiff_const.sub contDiff_fst)).mul contDiff_snd))).sub
      contDiff_const)
  have h_on_bot : ∀ z₀ ∈ extBot S C,
      ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (rExt S) z₀ ∧
      ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (FExt S C) z₀ := fun z₀ hz₀ => by
    have hr_loc : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun z : CappedExt U => S.r_sm (cappedBottom U z.val.1)) :=
      C.hr_bot_sm.comp (CappedExt.contMDiff_fst hU)
    have hr_at : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (rExt S) z₀ :=
      (hr_loc z₀).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_extBot S C).mem_nhds hz₀] with z hz; exact (extBot_eq S C hz).1)
    have hF_loc : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞
        (fun z : CappedExt U => collarOsc z.val.2 (C.β (S.r_sm (cappedBottom U z.val.1)))) := by
      have hs := CappedExt.contMDiff_snd hU
      have hb := C.hβ_sm.contMDiff.comp hr_loc
      unfold collarOsc
      exact (contMDiff_const.mul (hs.add
        (((contMDiff_const.mul hs).mul (contMDiff_const.sub hs)).mul hb))).sub contMDiff_const
    have hF_at : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (FExt S C) z₀ :=
      (hF_loc z₀).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_extBot S C).mem_nhds hz₀] with z hz; exact (extBot_eq S C hz).2)
    exact ⟨hr_at, hF_at⟩
  have h_on_top : ∀ z₀ ∈ extTop S C,
      ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (rExt S) z₀ ∧
      ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (FExt S C) z₀ := fun z₀ hz₀ => by
    let Uopen : TopologicalSpace.Opens P := ⟨U, hU⟩
    let r₁ : Uopen → ℝ := fun u => S.r_sm (cappedTop U u)
    have hr₁_at : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (rExt S) z₀ := by
      let projU : CappedExt U → Uopen := fun z =>
        if hu : z.val.1 ∈ U then (⟨z.val.1, hu⟩ : Uopen) else ⟨z₀.val.1, extTop_mem_U S C hz₀⟩
      have hproj_z₀ : projU z₀ = ⟨z₀.val.1, extTop_mem_U S C hz₀⟩ := dite_eq_left (extTop_mem_U S C hz₀)
      have hproj_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) ∞ projU z₀ := by
        rw [contMDiffAt_iff]
        have hopenU : IsOpen {z : CappedExt U | z.val.1 ∈ U} := hU.preimage (CappedExt.continuous_fst U)
        have hcont : ContinuousAt projU z₀ := by
          rw [show ContinuousAt projU z₀ ↔ ContinuousAt (fun z : CappedExt U => (projU z).1) z₀ from
            Topology.IsInducing.subtypeVal'.continuousAt_iff]
          exact (CappedExt.continuous_fst U).continuousAt.congr (by
            filter_upwards [hopenU.mem_nhds (extTop_mem_U S C hz₀)] with z hz; simp [projU, dite_eq_left hz])
        refine ⟨hcont, ?_⟩
        have hmd1 := (CappedExt.contMDiff_fst hU z₀)
        rw [contMDiffAt_iff] at hmd1
        refine hmd1.2.congr_of_eventuallyEq ?_ ?_
        · let he := chartAt Euc5 z₀
          have hmem : he z₀ ∈ he.target := he.map_source (mem_chart_source Euc5 z₀)
          have hpreU : IsOpen (he.target ∩ he.symm ⁻¹' {z : CappedExt U | z.val.1 ∈ U}) :=
            he.continuousOn_symm.isOpen_inter_preimage he.open_target hopenU
          have hmem' : he z₀ ∈ he.target ∩ he.symm ⁻¹' {z : CappedExt U | z.val.1 ∈ U} :=
            ⟨hmem, by change (he.symm (he z₀)).val.1 ∈ U; rw [he.left_inv (mem_chart_source Euc5 z₀)]; exact extTop_mem_U S C hz₀⟩
          filter_upwards [nhdsWithin_le_nhds (hpreU.mem_nhds hmem')] with y hy
          have hyU : (he.symm y).val.1 ∈ U := hy.2
          dsimp only [writtenInExtChartAt, extChartAt, Function.comp_apply]
          rw [hproj_z₀]
          change chartAt Euc4 z₀.val.1 (projU (he.symm y)).1 = chartAt Euc4 z₀.val.1 (he.symm y).val.1
          simp only [projU, dite_eq_left hyU]
        · dsimp only [writtenInExtChartAt, Function.comp_apply]
          rw [(extChartAt (𝓘(ℝ, Euc5)) z₀).left_inv (mem_extChartAt_source z₀), hproj_z₀]
          rfl
      have hcomp := (C.hr_top_sm (projU z₀)).comp z₀ hproj_at
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extTop S C).mem_nhds hz₀] with z hz
      have hzU := extTop_mem_U S C hz
      dsimp only [Function.comp_apply]
      rw [(extTop_eq S C hz).1]; simp only [projU, dite_eq_left hzU]
    have hF₁_at : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (FExt S C) z₀ := by
      have hs := CappedExt.contMDiff_snd hU z₀
      have hb := (C.hβ_sm.contMDiff (rExt S z₀)).comp z₀ hr₁_at
      have hloc : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞
          (fun z : CappedExt U => collarOsc z.val.2 (C.β (rExt S z))) z₀ := by
        unfold collarOsc
        exact (contMDiffAt_const.mul (hs.add
          (((contMDiffAt_const.mul hs).mul (contMDiffAt_const.sub hs)).mul hb))).sub contMDiffAt_const
      refine hloc.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extTop S C).mem_nhds hz₀] with z hz
      rw [(extTop_eq S C hz).2, (extTop_eq S C hz).1]
    exact ⟨hr₁_at, hF₁_at⟩
  have h_on_int : ∀ z₀ ∈ extInt U,
      ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (rExt S) z₀ ∧
      ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (FExt S C) z₀ := fun z₀ hz₀ => by
    let f : CappedExt U → CappedInterior U := fun z =>
      if h : 0 < z.val.2 ∧ z.val.2 < 1 then CappedExt.iotaIntInv U z h else CappedExt.iotaIntInv U z₀ hz₀
    have hf_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ f z₀ :=
      CappedExt.contMDiffAt_iotaIntInv hU f z₀ hz₀ fun z hz => by simp [f, dite_eq_left hz]
    have hr_at : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (rExt S) z₀ :=
      ((S.r_sm_smooth_int (f z₀)).comp z₀ hf_at).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_extInt U).mem_nhds hz₀] with z hz
        dsimp only [Function.comp_apply]
        unfold rExt; rw [dite_eq_right (not_le.mpr hz.1), dite_eq_left hz.2]
        have hz' : 0 < z.val.2 ∧ z.val.2 < 1 := hz
        simp only [f, dite_eq_left hz'])
    have hF_at : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (FExt S C) z₀ :=
      ((S.F_self_smooth_int (f z₀)).comp z₀ hf_at).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_extInt U).mem_nhds hz₀] with z hz
        dsimp only [Function.comp_apply]
        unfold FExt; rw [dite_eq_right (not_le.mpr hz.1), dite_eq_left hz.2]
        have hz' : 0 < z.val.2 ∧ z.val.2 < 1 := hz
        simp only [f, dite_eq_left hz'])
    exact ⟨hr_at, hF_at⟩
  refine ⟨fun z => ?_, fun z => ?_⟩
  · by_cases h0 : z.val.2 ≤ 0
    · exact (h_on_bot z (Or.inl h0)).1
    · by_cases h1 : z.val.2 < 1
      · exact (h_on_int z ⟨lt_of_not_ge h0, h1⟩).1
      · exact (h_on_top z (Or.inl (le_of_not_gt h1))).1
  · by_cases h0 : z.val.2 ≤ 0
    · exact (h_on_bot z (Or.inl h0)).2
    · by_cases h1 : z.val.2 < 1
      · exact (h_on_int z ⟨lt_of_not_ge h0, h1⟩).2
      · exact (h_on_top z (Or.inl (le_of_not_gt h1))).2

/-- Canonical homeomorphism `CappedCylinder U ≃ₜ {z : CappedExt U // -1/2 ≤ FExt S C z ∧ FExt S C z ≤ 11/2}`! -/
def cappedCylinderEquivExtStrip (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) :
    CappedCylinder U ≃ₜ {z : CappedExt U // (-1 / 2 : ℝ) ≤ FExt S C z ∧ FExt S C z ≤ 11 / 2} where
  toFun w :=
    let z : CappedExt U := ⟨(w.1.1, (w.1.2 : ℝ)), ⟨by linarith [w.1.2.2.1], by
      rcases w.2 with hlt | hu
      · exact Or.inl hlt
      · exact Or.inr ⟨hu, by linarith [w.1.2.2.2]⟩⟩⟩
    ⟨z, by
      by_cases h0 : z.val.2 ≤ 0
      · have hw0 : z.val.2 = 0 := le_antisymm h0 w.1.2.2.1
        have hF : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedBottom U z.val.1))) := by
          unfold FExt; exact dite_eq_left h0
        rw [hF, hw0, collarOsc_zero]; norm_num
      · by_cases h1 : z.val.2 < 1
        · have hwI : 0 < z.val.2 ∧ z.val.2 < 1 := ⟨lt_of_not_ge h0, h1⟩
          unfold FExt; rw [dite_eq_right h0, dite_eq_left h1]
          have hb := S.F_self_int_bounds (CappedExt.iotaIntInv U z hwI)
          exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
        · have hw1 : z.val.2 = 1 := le_antisymm w.1.2.2.2 (le_of_not_gt h1)
          have hzU : z.val.1 ∈ U := CappedExt.mem_U_of_one_le (z := z) (le_of_not_gt h1)
          have hF : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedTop U ⟨z.val.1, hzU⟩))) := by
            unfold FExt; rw [dite_eq_right h0, dite_eq_right h1]
          rw [hF, hw1, collarOsc_one]; norm_num⟩
  invFun z :=
    have h01 : 0 ≤ z.1.val.2 ∧ z.1.val.2 ≤ 1 := by
      constructor
      · by_contra hlt; push Not at hlt
        have hF : FExt S C z.1 = collarOsc z.1.val.2 (C.β (S.r_sm (cappedBottom U z.1.val.1))) := by
          unfold FExt; rw [dite_eq_left hlt.le]
        have hltF := collarOsc_lt_bot z.1.val_snd_gt hlt (C.hβ_bound (S.r_sm (cappedBottom U z.1.val.1)))
        linarith [z.2.1]
      · by_contra hgt; push Not at hgt
        have hF : FExt S C z.1 = collarOsc z.1.val.2
            (C.β (S.r_sm (cappedTop U ⟨z.1.val.1, CappedExt.mem_U_of_one_le hgt.le⟩))) := by
          unfold FExt; rw [dite_eq_right (by linarith), dite_eq_right (by linarith)]
        have hgtF := collarOsc_gt_top hgt z.1.val_snd_lt
          (C.hβ_bound (S.r_sm (cappedTop U ⟨z.1.val.1, CappedExt.mem_U_of_one_le hgt.le⟩)))
        linarith [z.2.2]
    ⟨(z.1.val.1, ⟨z.1.val.2, h01.1, h01.2⟩), by
      rcases z.1.prop.2 with hlt | hu
      · exact Or.inl (Subtype.mk_lt_mk.mpr hlt)
      · exact Or.inr hu.1⟩
  left_inv w := Subtype.ext (Prod.ext rfl (Subtype.ext rfl))
  right_inv z := Subtype.ext (CappedExt.ext rfl)
  continuous_toFun :=
    ((CappedExt.isInducing_val U).continuous_iff.mpr
      ((_root_.continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_subtype_val.comp (_root_.continuous_snd.comp continuous_subtype_val)))).subtype_mk _
  continuous_invFun :=
    (((CappedExt.continuous_fst U).comp continuous_subtype_val).prodMk
      (((CappedExt.continuous_snd U).comp continuous_subtype_val).subtype_mk _)).subtype_mk _

lemma cappedCylinderEquivExtStrip_F_and_r (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) (w : CappedCylinder U) :
    FExt S C (cappedCylinderEquivExtStrip S C w).1 = S.F_self w ∧
    rExt S (cappedCylinderEquivExtStrip S C w).1 = S.r_sm w := by
  let z := (cappedCylinderEquivExtStrip S C w).1
  have hzv1 : z.val.1 = w.1.1 := rfl
  have hzv2 : z.val.2 = (w.1.2 : ℝ) := rfl
  by_cases h0 : z.val.2 ≤ 0
  · have hw0 : (w.1.2 : ℝ) = 0 := le_antisymm h0 w.1.2.2.1
    have hwb : w = cappedBottom U w.1.1 := Subtype.ext (Prod.ext rfl (Subtype.ext hw0))
    have hFb : S.F_self w = -1 / 2 := by rw [hwb, S.F_self_bot]; ring
    have hF : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedBottom U z.val.1))) := by
      unfold FExt; exact dite_eq_left h0
    have hr : rExt S z = S.r_sm (cappedBottom U z.val.1) := by
      unfold rExt; exact dite_eq_left h0
    exact ⟨by change FExt S C z = S.F_self w; rw [hF, hzv2, hw0, collarOsc_zero, hFb],
           by change rExt S z = S.r_sm w; rw [hr, hzv1, ← hwb]⟩
  · by_cases h1 : z.val.2 < 1
    · have hwI : 0 < z.val.2 ∧ z.val.2 < 1 := ⟨lt_of_not_ge h0, h1⟩
      have heq : (CappedExt.iotaIntInv U z hwI).1 = w :=
        Subtype.ext (Prod.ext rfl (Subtype.ext rfl))
      exact ⟨by change FExt S C z = S.F_self w; unfold FExt; rw [dite_eq_right h0, dite_eq_left h1, heq],
             by change rExt S z = S.r_sm w; unfold rExt; rw [dite_eq_right h0, dite_eq_left h1, heq]⟩
    · have hw1 : (w.1.2 : ℝ) = 1 := le_antisymm w.1.2.2.2 (le_of_not_gt h1)
      have hwu : w.1.1 ∈ U := by
        rcases w.2 with hlt | hu
        · exact absurd (show (w.1.2 : ℝ) < 1 from hlt) (by linarith)
        · exact hu
      have hwt : w = cappedTop U ⟨w.1.1, hwu⟩ := Subtype.ext (Prod.ext rfl (Subtype.ext hw1))
      have hFt : S.F_self w = 11 / 2 := by rw [hwt]; exact S.F_self_top ⟨w.1.1, hwu⟩
      have hzU : z.val.1 ∈ U := CappedExt.mem_U_of_one_le (le_of_not_gt h1)
      have hF : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedTop U ⟨z.val.1, hzU⟩))) := by
        unfold FExt; rw [dite_eq_right h0, dite_eq_right h1]
      have hr : rExt S z = S.r_sm (cappedTop U ⟨z.val.1, hzU⟩) := by
        unfold rExt; rw [dite_eq_right h0, dite_eq_right h1]
      exact ⟨by change FExt S C z = S.F_self w; rw [hF, hzv2, hw1, collarOsc_one, hFt],
             by change rExt S z = S.r_sm w; rw [hr]; exact congrArg S.r_sm hwt.symm⟩

private lemma FExt_eq_bot_iff (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) (z : CappedExt U) :
    FExt S C z = -1 / 2 ↔ z.val.2 = 0 := by
  constructor
  · intro hF
    by_cases h0 : z.val.2 ≤ 0
    · by_contra hne
      have hlt : z.val.2 < 0 := lt_of_le_of_ne h0 hne
      unfold FExt at hF; rw [dite_eq_left h0] at hF
      linarith [collarOsc_lt_bot z.val_snd_gt hlt (C.hβ_bound (S.r_sm (cappedBottom U z.val.1)))]
    · by_cases h1 : z.val.2 < 1
      · unfold FExt at hF; rw [dite_eq_right h0, dite_eq_left h1] at hF
        linarith [(S.F_self_int_bounds (CappedExt.iotaIntInv U z ⟨lt_of_not_ge h0, h1⟩)).1]
      · have hge : 1 ≤ z.val.2 := le_of_not_gt h1
        have hF' : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedTop U ⟨z.val.1,
            CappedExt.mem_U_of_one_le hge⟩))) := by unfold FExt; rw [dite_eq_right h0, dite_eq_right h1]
        rw [hF'] at hF
        rcases eq_or_lt_of_le hge with heq1 | hgt1
        · rw [← heq1, collarOsc_one] at hF; norm_num at hF
        · linarith [collarOsc_gt_top hgt1 z.val_snd_lt
            (C.hβ_bound (S.r_sm (cappedTop U ⟨z.val.1, CappedExt.mem_U_of_one_le hge⟩)))]
  · intro h0
    have hF' : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedBottom U z.val.1))) := by
      unfold FExt; exact dite_eq_left h0.le
    rw [hF', h0, collarOsc_zero]

private lemma FExt_eq_top_iff (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) (z : CappedExt U) :
    FExt S C z = 11 / 2 ↔ z.val.2 = 1 := by
  constructor
  · intro hF
    by_cases h0 : z.val.2 ≤ 0
    · have hF' : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedBottom U z.val.1))) := by
        unfold FExt; exact dite_eq_left h0
      rw [hF'] at hF
      rcases eq_or_lt_of_le h0 with heq0 | hlt0
      · rw [heq0, collarOsc_zero] at hF; norm_num at hF
      · linarith [collarOsc_lt_bot z.val_snd_gt hlt0 (C.hβ_bound (S.r_sm (cappedBottom U z.val.1)))]
    · by_cases h1 : z.val.2 < 1
      · unfold FExt at hF; rw [dite_eq_right h0, dite_eq_left h1] at hF
        linarith [(S.F_self_int_bounds (CappedExt.iotaIntInv U z ⟨lt_of_not_ge h0, h1⟩)).2]
      · have hge : 1 ≤ z.val.2 := le_of_not_gt h1
        by_contra hne
        have hgt : 1 < z.val.2 := lt_of_le_of_ne hge (Ne.symm hne)
        have hF' : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedTop U ⟨z.val.1,
            CappedExt.mem_U_of_one_le hge⟩))) := by unfold FExt; rw [dite_eq_right h0, dite_eq_right h1]
        rw [hF'] at hF
        linarith [collarOsc_gt_top hgt z.val_snd_lt
          (C.hβ_bound (S.r_sm (cappedTop U ⟨z.val.1, CappedExt.mem_U_of_one_le hge⟩)))]
  · intro h1
    have hzU : z.val.1 ∈ U := CappedExt.mem_U_of_one_le h1.ge
    have hF' : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedTop U ⟨z.val.1, hzU⟩))) := by
      unfold FExt; rw [dite_eq_right (by linarith), dite_eq_right (by linarith)]
    rw [hF', h1, collarOsc_one]

private lemma extInt_of_FExt_Ioo (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) {z : CappedExt U}
    (h1 : -1 / 2 < FExt S C z) (h2 : FExt S C z < 11 / 2) :
    0 < z.val.2 ∧ z.val.2 < 1 := by
  constructor
  · by_contra hle; push Not at hle
    have hF' : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedBottom U z.val.1))) := by
      unfold FExt; exact dite_eq_left hle
    rw [hF'] at h1
    rcases eq_or_lt_of_le hle with h0 | hlt
    · rw [h0, collarOsc_zero] at h1; linarith
    · linarith [collarOsc_lt_bot z.val_snd_gt hlt (C.hβ_bound (S.r_sm (cappedBottom U z.val.1)))]
  · by_contra hge; push Not at hge
    have hF' : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedTop U ⟨z.val.1,
        CappedExt.mem_U_of_one_le hge⟩))) := by unfold FExt; rw [dite_eq_right (by linarith), dite_eq_right (not_lt.mpr hge)]
    rw [hF'] at h2
    rcases eq_or_lt_of_le hge with h1' | hgt
    · rw [← h1', collarOsc_one] at h2; linarith
    · linarith [collarOsc_gt_top hgt z.val_snd_lt
        (C.hβ_bound (S.r_sm (cappedTop U ⟨z.val.1, CappedExt.mem_U_of_one_le hge⟩)))]

/-- Canonical homeomorphism `{z : CappedExt U // FExt S C z = -1/2} ≃ₜ P`. -/
def extBotLevelEquiv (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) :
    {z : CappedExt U // FExt S C z = -1 / 2} ≃ₜ P where
  toFun z := z.1.val.1
  invFun x := ⟨⟨(x, 0), ⟨by norm_num, Or.inl (by norm_num)⟩⟩,
    (FExt_eq_bot_iff S C _).mpr rfl⟩
  left_inv z := Subtype.ext (CappedExt.ext (Prod.ext rfl ((FExt_eq_bot_iff S C z.1).mp z.2).symm))
  right_inv _ := rfl
  continuous_toFun := (CappedExt.continuous_fst U).comp continuous_subtype_val
  continuous_invFun :=
    ((CappedExt.isInducing_val U).continuous_iff.mpr (continuous_id.prodMk continuous_const)).subtype_mk _

/-- Canonical homeomorphism `{z : CappedExt U // FExt S C z = 11/2} ≃ₜ (⟨U, hU⟩ : Opens P)`. -/
def extTopLevelEquiv (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) :
    {z : CappedExt U // FExt S C z = 11 / 2} ≃ₜ (⟨U, hU⟩ : TopologicalSpace.Opens P) where
  toFun z := ⟨z.1.val.1, CappedExt.mem_U_of_one_le (le_of_eq ((FExt_eq_top_iff S C z.1).mp z.2).symm)⟩
  invFun u := ⟨⟨(u.1, 1), ⟨by norm_num, Or.inr ⟨u.2, by norm_num⟩⟩⟩,
    (FExt_eq_top_iff S C _).mpr rfl⟩
  left_inv z := Subtype.ext (CappedExt.ext (Prod.ext rfl ((FExt_eq_top_iff S C z.1).mp z.2).symm))
  right_inv _ := Subtype.ext rfl
  continuous_toFun := ((CappedExt.continuous_fst U).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((CappedExt.isInducing_val U).continuous_iff.mpr
      (continuous_subtype_val.prodMk continuous_const)).subtype_mk _

/-- Canonical `C^∞` level homeomorphism `{z : CappedExt U // FExt S C z = c} ≃ₜ {w : CappedInterior U // S.F_self w.1 = c}`
for every interior level `c ∈ (-1/2, 11/2)`. -/
def extInteriorLevelEquiv (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) {c : ℝ} (hc1 : -1 / 2 < c) (hc2 : c < 11 / 2) :
    {z : CappedExt U // FExt S C z = c} ≃ₜ {w : CappedInterior U // S.F_self w.1 = c} where
  toFun z :=
    let h := extInt_of_FExt_Ioo S C (z.2.symm ▸ hc1) (z.2.symm ▸ hc2)
    ⟨CappedExt.iotaIntInv U z.1 h, by
      have hF := z.2
      unfold FExt at hF; rw [dite_eq_right (not_le.mpr h.1), dite_eq_left h.2] at hF
      exact hF⟩
  invFun w := ⟨CappedExt.iotaInt U w.1, (FExt_iotaInt S C w.1).trans w.2⟩
  left_inv z := Subtype.ext (CappedExt.ext rfl)
  right_inv w := Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext rfl))))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.subtype_mk ?_ _
    refine Continuous.subtype_mk ?_ _
    exact ((CappedExt.continuous_fst U).comp continuous_subtype_val).prodMk
      (((CappedExt.continuous_snd U).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := ((CappedExt.continuous_iotaInt U).comp continuous_subtype_val).subtype_mk _

lemma extInteriorLevelEquiv_contMDiff (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) {c : ℝ} (hc1 : -1 / 2 < c) (hc2 : c < 11 / 2)
    (hreg_int : ∀ w : CappedInterior U, S.F_self w.1 = c → ¬ IsCriticalPt 5 (fun w : CappedInterior U => S.F_self w.1) w)
    (hreg_ext : let _ := CappedExt.chartedSpace hU; let _ := CappedExt.isManifold hU
      ∀ z : CappedExt U, FExt S C z = c → ¬ IsCriticalPt 5 (FExt S C) z) :
    let _ := CappedExt.chartedSpace hU
    let _ := CappedExt.isManifold hU
    let hF_sm := (contMDiff_rExt_and_FExt S C).2
    let _ := regularLevelChartedSpace hF_sm hreg_ext
    let _ := regularLevelChartedSpace (g := fun w : CappedInterior U => S.F_self w.1) S.F_self_smooth_int hreg_int
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (extInteriorLevelEquiv S C hc1 hc2) ∧
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (extInteriorLevelEquiv S C hc1 hc2).symm := by
  intro _ _ hF_sm _ _
  let _ := (regular_level_is_smooth_4manifold hF_sm hreg_ext).1
  let _ := (regular_level_is_smooth_4manifold (g := fun w : CappedInterior U => S.F_self w.1) S.F_self_smooth_int hreg_int).1
  constructor
  · intro z₀
    refine contMDiffAt_regularLevel_subtype_mk (g := fun w : CappedInterior U => S.F_self w.1) S.F_self_smooth_int hreg_int ?_
    have hz₀ := extInt_of_FExt_Ioo S C (z₀.2.symm ▸ hc1) (z₀.2.symm ▸ hc2)
    let f : CappedExt U → CappedInterior U := fun z =>
      if h : 0 < z.val.2 ∧ z.val.2 < 1 then CappedExt.iotaIntInv U z h
      else CappedExt.iotaIntInv U z₀.1 hz₀
    have hf_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ f z₀.1 :=
      CappedExt.contMDiffAt_iotaIntInv hU f z₀.1 hz₀ fun z hz => by simp [f, dite_eq_left hz]
    have hcomp := hf_at.comp z₀ ((regular_level_is_smooth_4manifold hF_sm hreg_ext).2 z₀)
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    have hz := extInt_of_FExt_Ioo S C (z.2.symm ▸ hc1) (z.2.symm ▸ hc2)
    change CappedExt.iotaIntInv U z.1 hz = f z.1
    simp [f, dite_eq_left hz]
  · intro w₀
    refine contMDiffAt_regularLevel_subtype_mk hF_sm hreg_ext ?_
    exact (CappedExt.contMDiff_iotaInt hU w₀.1).comp w₀
      ((regular_level_is_smooth_4manifold (g := fun w : CappedInterior U => S.F_self w.1) S.F_self_smooth_int hreg_int).2 w₀)

lemma isCompact_ext_sublevel (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) {a b : ℝ} (ha : -1 / 2 ≤ a) (hb : b ≤ 11 / 2) (B : ℝ) :
    IsCompact {z : CappedExt U | rExt S z ≤ B ∧ a ≤ FExt S C z ∧ FExt S C z ≤ b} := by
  let e := cappedCylinderEquivExtStrip S C
  let K_cyl : Set (CappedCylinder U) := {w | S.r_sm w ≤ B ∧ a ≤ S.F_self w ∧ S.F_self w ≤ b}
  have hK_cpt : IsCompact K_cyl :=
    (S.sublevel_compact B).inter_right
      ((isClosed_le continuous_const S.F_self_continuous).inter
        (isClosed_le S.F_self_continuous continuous_const))
  have hEq : {z : CappedExt U | rExt S z ≤ B ∧ a ≤ FExt S C z ∧ FExt S C z ≤ b} =
      (fun w => (e w).1) '' K_cyl := by
    ext z; constructor
    · rintro ⟨hr, hFa, hFb⟩
      have hz_strip : (-1 / 2 : ℝ) ≤ FExt S C z ∧ FExt S C z ≤ 11 / 2 := ⟨ha.trans hFa, hFb.trans hb⟩
      let w := e.symm ⟨z, hz_strip⟩
      have hew : (e w).1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz_strip⟩)
      have hFr := cappedCylinderEquivExtStrip_F_and_r S C w
      rw [hew] at hFr
      exact ⟨w, ⟨hFr.2 ▸ hr, hFr.1 ▸ hFa, hFr.1 ▸ hFb⟩, hew⟩
    · rintro ⟨w, ⟨hr, hFa, hFb⟩, rfl⟩
      have hFr := cappedCylinderEquivExtStrip_F_and_r S C w
      exact ⟨hFr.2.symm ▸ hr, hFr.1.symm ▸ hFa, hFr.1.symm ▸ hFb⟩
  rw [hEq]
  exact hK_cpt.image (continuous_subtype_val.comp e.continuous)


private lemma euc4ProdRealIsoEuc5_symm_e4 :
    euc4ProdRealIsoEuc5.symm (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) = (0, 1) := by
  apply Prod.ext
  · ext i; fin_cases i <;> simp [euc4ProdRealIsoEuc5, EuclideanSpace.single]
  · simp [euc4ProdRealIsoEuc5, EuclideanSpace.single]

/-- Helper: evaluating `chartVec (chartAt Euc5 x) X` at `chartAt Euc5 x x` returns `X x`. -/
private lemma chartVec_chartAt_self_5d {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (X : ∀ x : M, TangentSpace (𝓘(ℝ, Euc5)) x) (x : M) :
    chartVec (chartAt Euc5 x) X (chartAt Euc5 x x) = X x := by
  let e := chartAt Euc5 x
  have hx : x ∈ e.source := mem_chart_source Euc5 x
  have hxt : e x ∈ e.target := e.map_source hx
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) x
  have hmd : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e x :=
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hev : writtenInExtChartAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) x e =ᶠ[𝓝 (extChartAt (𝓘(ℝ, Euc5)) x x)] id := by
    filter_upwards [e.open_target.mem_nhds hxt] with w hw
    exact e.right_inv hw
  change (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm (e x)) (X (e.symm (e x))) : Euc5) = X x
  have hcast : ∀ {z₁ z₂ : M} (h : z₁ = z₂),
      (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e z₁ (X z₁) : Euc5) =
        (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e z₂ (X z₂) : Euc5) := fun h => by subst h; rfl
  rw [hcast (e.left_inv hx)]
  simp only [mfderiv, hmd, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rw [hev.fderiv_eq, fderiv_id]; rfl

private lemma verticalExtVF_lieDeriv_on_collar (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) {z : CappedExt U} (hz : z ∈ extBot S C ∪ extTop S C) :
    let _ := CappedExt.chartedSpace hU
    let _ := CappedExt.isManifold hU
    (verticalExtVF hU).lieDeriv (rExt S) z = 0 ∧
    (verticalExtVF hU).lieDeriv (FExt S C) z =
      6 * (1 + (1 / 4 : ℝ) * (1 - 2 * z.val.2) * C.β (rExt S z)) := by
  intro _ _
  have hrF_sm := contMDiff_rExt_and_FExt S C
  let e := chartAt Euc5 z
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedExt U) :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) z
  have hzs : z ∈ e.source := mem_chart_source Euc5 z
  have hzt : e z ∈ e.target := e.map_source hzs
  have hcv : chartVec e (verticalExtVF hU).toFun (e z) = EuclideanSpace.single (4 : Fin 5) (1 : ℝ) :=
    chartVec_chartAt_self_5d (verticalExtVF hU).toFun z
  have hopen_col : IsOpen (extBot S C ∪ extTop S C) := (isOpen_extBot S C).union (isOpen_extTop S C)
  have hline_col : ∀ᶠ τ in 𝓝 (0 : ℝ),
      let yτ := e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)
      yτ ∈ e.target ∧ e.symm yτ ∈ extBot S C ∪ extTop S C ∧
      (e.symm yτ).val = (z.val.1, z.val.2 + τ) := by
    have hO : IsOpen (e.target ∩ e.symm ⁻¹' (extBot S C ∪ extTop S C)) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hopen_col
    have hcont : Continuous (fun τ : ℝ => e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : e z ∈ e.target ∩ e.symm ⁻¹' (extBot S C ∪ extTop S C) :=
      ⟨hzt, by change e.symm (e z) ∈ extBot S C ∪ extTop S C; rwa [e.left_inv hzs]⟩
    filter_upwards [hcont.continuousAt.eventually (by dsimp only; rw [zero_smul, add_zero]; exact hO.mem_nhds hmem)]
      with τ hτ
    refine ⟨hτ.1, hτ.2, ?_⟩
    rw [CappedExt.chartAt_symm_val hU z hτ.1]
    have h1 : (euc4ProdRealIsoEuc5.symm (e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).1 =
        chartAt Euc4 z.val.1 z.val.1 := by
      have : (euc4ProdRealIsoEuc5.symm (e z)).1 = chartAt Euc4 z.val.1 z.val.1 := by
        rw [CappedExt.chartAt_apply hU z z, ContinuousLinearEquiv.symm_apply_apply]
      rw [← this]; ext i; fin_cases i <;> simp [euc4ProdRealIsoEuc5, EuclideanSpace.single]
    have h2 : (euc4ProdRealIsoEuc5.symm (e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).2 = z.val.2 + τ := by
      have : (euc4ProdRealIsoEuc5.symm (e z)).2 = z.val.2 := by
        rw [CappedExt.chartAt_apply hU z z, ContinuousLinearEquiv.symm_apply_apply]
      rw [map_add, map_smul, euc4ProdRealIsoEuc5_symm_e4]; simp [this]
    rw [h1, (chartAt Euc4 z.val.1).left_inv (mem_chart_source Euc4 z.val.1), h2]
  have hconst_r : (fun τ : ℝ => (rExt S ∘ e.symm) (e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => rExt S z := by
    rcases hz with hzb | hzt_mem
    · have hOb := (e.continuousOn_symm.isOpen_inter_preimage e.open_target (isOpen_extBot S C))
      have hcont : Continuous (fun τ : ℝ => e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem : e z ∈ e.target ∩ e.symm ⁻¹' extBot S C := ⟨hzt, by change e.symm (e z) ∈ extBot S C; rwa [e.left_inv hzs]⟩
      filter_upwards [hline_col, hcont.continuousAt.eventually (by dsimp only; rw [zero_smul, add_zero]; exact hOb.mem_nhds hmem)]
        with τ hτ hτb
      change rExt S (e.symm _) = rExt S z
      rw [(extBot_eq S C hτb.2).1, (extBot_eq S C hzb).1, hτ.2.2]
    · have hOt := (e.continuousOn_symm.isOpen_inter_preimage e.open_target (isOpen_extTop S C))
      have hcont : Continuous (fun τ : ℝ => e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem : e z ∈ e.target ∩ e.symm ⁻¹' extTop S C := ⟨hzt, by change e.symm (e z) ∈ extTop S C; rwa [e.left_inv hzs]⟩
      filter_upwards [hline_col, hcont.continuousAt.eventually (by dsimp only; rw [zero_smul, add_zero]; exact hOt.mem_nhds hmem)]
        with τ hτ hτt
      change rExt S (e.symm _) = rExt S z
      rw [(extTop_eq S C hτt.2).1, (extTop_eq S C hzt_mem).1]
      have hfst : (e.symm (e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).val.1 = z.val.1 := by
        rw [hτ.2.2]
      exact congrArg S.r_sm (congrArg (cappedTop U) (Subtype.ext hfst))
  have hF_ev : (fun τ : ℝ => (FExt S C ∘ e.symm) (e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) =ᶠ[𝓝 (0 : ℝ)]
      fun τ => collarOsc (z.val.2 + τ) (C.β (rExt S z)) := by
    filter_upwards [hline_col, hconst_r] with τ hτ hrτ
    dsimp only [Function.comp_apply] at hrτ
    change FExt S C (e.symm _) = _
    have hF_col : FExt S C (e.symm (e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) =
        collarOsc (e.symm (e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).val.2
          (C.β (rExt S (e.symm (e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))))) := by
      rcases hτ.2.1 with htb | htt
      · rw [(extBot_eq S C htb).2, (extBot_eq S C htb).1]
      · rw [(extTop_eq S C htt).2, (extTop_eq S C htt).1]
    rw [hF_col, hτ.2.2, hrτ]
  have hlie_r := (verticalExtVF hU).lieDeriv_chart hrF_sm.1 he hzt
  rw [e.left_inv hzs, hcv] at hlie_r
  have hlie_F := (verticalExtVF hU).lieDeriv_chart hrF_sm.2 he hzt
  rw [e.left_inv hzs, hcv] at hlie_F
  have hline_d : HasDerivAt (fun τ : ℝ => e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))
      (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).const_add (e z)
  have hdr_at : HasFDerivAt (rExt S ∘ e.symm) (fderiv ℝ (rExt S ∘ e.symm) (e z))
      (e z + (0 : ℝ) • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) := by
    rw [zero_smul, add_zero]
    exact (((contDiffOn_comp_chart_symm le_rfl he hrF_sm.1).contDiffAt (e.open_target.mem_nhds hzt)).differentiableAt (by simp)).hasFDerivAt
  have hdF_at : HasFDerivAt (FExt S C ∘ e.symm) (fderiv ℝ (FExt S C ∘ e.symm) (e z))
      (e z + (0 : ℝ) • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) := by
    rw [zero_smul, add_zero]
    exact (((contDiffOn_comp_chart_symm le_rfl he hrF_sm.2).contDiffAt (e.open_target.mem_nhds hzt)).differentiableAt (by simp)).hasFDerivAt
  have hdr := hdr_at.comp_hasDerivAt (0 : ℝ) hline_d
  have hdF := hdF_at.comp_hasDerivAt (0 : ℝ) hline_d
  constructor
  · rw [hlie_r]
    exact (hdr.congr_of_eventuallyEq hconst_r.symm).unique (hasDerivAt_const (0 : ℝ) (rExt S z))
  · rw [hlie_F]
    have hd_osc : HasDerivAt (fun τ : ℝ => collarOsc (z.val.2 + τ) (C.β (rExt S z)))
        (6 * (1 + (1 / 4 : ℝ) * (1 - 2 * z.val.2) * C.β (rExt S z))) 0 := by
      unfold collarOsc
      have h1 : HasDerivAt (fun τ : ℝ => z.val.2 + τ) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add z.val.2
      have h2 : HasDerivAt (fun τ : ℝ => 1 - (z.val.2 + τ)) (-1) 0 := by
        simpa using h1.const_sub 1
      have h3 := ((h1.const_mul (1 / 4 : ℝ)).mul h2).mul_const (C.β (rExt S z))
      have h4 := ((h1.add h3).const_mul (6 : ℝ)).sub_const (1 / 2 : ℝ)
      convert h4 using 1; ring
    exact (hdF.congr_of_eventuallyEq hF_ev.symm).unique hd_osc
private lemma chartVec_chartAt_self_cast_5d {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (X : ∀ x : M, TangentSpace (𝓘(ℝ, Euc5)) x) (x : M) :
    chartVec (chartAt Euc5 x) X (chartAt Euc5 x x) = tangentSpaceCastModel (𝓘(ℝ, Euc5)) x (X x) :=
  chartVec_chartAt_self_5d X x


set_option maxHeartbeats 1500000 in
private theorem exists_cap_ascent_field_5d
    (S : BoundedSpreadPure23Data5D hU D eU δ) (C : BoundedSpreadPure23Collar5D S)
    (q : CappedExt U → ℝ)
    (hq_sm : letI := CappedExt.chartedSpace hU;
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ q)
    (hq : ∀ z, q z ∈ Icc (0 : ℝ) 1)
    (hq_int : tsupport q ⊆ extInt U)
    (hq_col : ∀ z, q z ≠ 1 → z ∈ extBot S C ∪ extTop S C) :
    let _ := CappedExt.chartedSpace hU
    let _ := CappedExt.isManifold hU
    ∃ X_ext : SmoothVectorField 5 (CappedExt U),
      (∀ z, 0 ≤ X_ext.lieDeriv (FExt S C) z) ∧
      (∀ z, 0 < X_ext.lieDeriv (FExt S C) z ↔ ¬ IsCriticalPt 5 (FExt S C) z) ∧
      (∀ z, IsCriticalPt 5 (FExt S C) z →
        ∃ w : CappedInterior U, z = CappedExt.iotaInt U w ∧ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (FExt S C) (CappedExt.iotaInt U w) ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) w) ∧
      (∀ (z) (hz : z ∈ extInt U), X_ext.toFun z =
        (1 - q z) • (verticalExtVF hU).toFun z +
          (tangentSpaceCastModel (𝓘(ℝ, Euc5)) z).symm
            (q z • tangentSpaceCastModel (𝓘(ℝ, Euc5)) (CappedExt.iotaIntInv U z hz)
              (S.X_self.toFun (CappedExt.iotaIntInv U z hz)))) ∧
      (∀ z, q z = 0 → X_ext.toFun z = (verticalExtVF hU).toFun z) := by
  classical
  intro _ _
  have hrF_sm := contMDiff_rExt_and_FExt S C
  have hF_sm := hrF_sm.2
  have hcrit_int : ∀ w : CappedInterior U,
      IsCriticalPt 5 (FExt S C) (CappedExt.iotaInt U w) ↔ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := fun w => by
    rw [← mfderivReal_eq_zero_iff 5, ← mfderivReal_eq_zero_iff 5]
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, ℝ)) w
      ((hF_sm (CappedExt.iotaInt U w)).mdifferentiableAt (by simp))
      ((CappedExt.contMDiff_iotaInt hU w).mdifferentiableAt (by simp))
    have hfun : (FExt S C) ∘ (CappedExt.iotaInt U) = S.F_self ∘ Subtype.val := funext (FExt_iotaInt S C)
    rw [hfun, CappedExt.mfderiv_iotaInt_eq_id hU w] at hcomp
    have hpt : ∀ v : Euc5, mfderivReal 5 (S.F_self ∘ Subtype.val) w v =
        mfderivReal 5 (FExt S C) (CappedExt.iotaInt U w) v := fun v =>
      congrArg (fun L => (L v : ℝ)) hcomp
    constructor <;> intro h <;> ext v
    · rw [hpt v]; exact congrArg (fun L => L v) h
    · rw [← hpt v]; exact congrArg (fun L => L v) h
  have hreg_collar : ∀ z ∈ extBot S C ∪ extTop S C, ¬ IsCriticalPt 5 (FExt S C) z := fun z hz => by
    have hv := (verticalExtVF_lieDeriv_on_collar S C hz).2
    have hpos : 0 < (verticalExtVF hU).lieDeriv (FExt S C) z := by
      rw [hv]; linarith [collarOsc_deriv_t_ge z.val_snd_gt z.val_snd_lt (C.hβ_bound (rExt S z))]
    exact not_isCriticalPt_of_lieDeriv_pos hpos
  have hcrit_to_int : ∀ z : CappedExt U, IsCriticalPt 5 (FExt S C) z →
      ∃ w : CappedInterior U, z = CappedExt.iotaInt U w ∧ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := by
    intro z hcz
    have hz_n0 : ¬ z.val.2 ≤ 0 := fun h0 => hreg_collar z (Or.inl (Or.inl h0)) hcz
    have hz_n1 : ¬ 1 ≤ z.val.2 := fun h1 => hreg_collar z (Or.inr (Or.inl h1)) hcz
    have hz_int : 0 < z.val.2 ∧ z.val.2 < 1 := ⟨lt_of_not_ge hz_n0, lt_of_not_ge hz_n1⟩
    refine ⟨CappedExt.iotaIntInv U z hz_int, (CappedExt.iotaInt_iotaIntInv U z hz_int).symm, ?_⟩
    exact (hcrit_int _).mp (by rwa [CappedExt.iotaInt_iotaIntInv])
  let X_int_fun : ∀ z : CappedExt U, TangentSpace (𝓘(ℝ, Euc 5)) z := fun z =>
    if h : 0 < z.val.2 ∧ z.val.2 < 1 then
      (tangentSpaceCastModel (𝓘(ℝ, Euc 5)) z).symm
        ((q z) • tangentSpaceCastModel (𝓘(ℝ, Euc 5)) (CappedExt.iotaIntInv U z h)
          (S.X_self.toFun (CappedExt.iotaIntInv U z h)))
    else 0
  have hXint_sm : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedExt U),
      ContDiffOn ℝ ∞ (chartVec e X_int_fun) e.target := by
    intro e he y hy
    refine ContDiffAt.contDiffWithinAt ?_
    let x := e.symm y
    have hx : x ∈ e.source := e.map_target hy
    by_cases hx_tsupp : x ∈ tsupport (q)
    · have hx_int : 0 < x.val.2 ∧ x.val.2 < 1 := hq_int hx_tsupp
      let w₀ : CappedInterior U := CappedExt.iotaIntInv U x hx_int
      let eI := chartAt Euc5 w₀
      let eE := chartAt Euc5 x
      have heE : eE = CappedExt.mkLoChart U (chartAt Euc4 x.val.1) := by
        change (if x.val.2 < 1 then CappedExt.mkLoChart U (chartAt Euc4 x.val.1)
          else CappedExt.mkHiChart hU (chartAt Euc4 x.val.1)) = _
        rw [ite_eq_left hx_int.2]
      have hO : IsOpen (e.target ∩ e.symm ⁻¹' (extInt U ∩ eE.source)) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target ((isOpen_extInt U).inter eE.open_source)
      have hyO : y ∈ e.target ∩ e.symm ⁻¹' (extInt U ∩ eE.source) :=
        ⟨hy, hx_int, mem_chart_source Euc5 x⟩
      have hopen_img : IsOpen (eE '' (eE.source ∩ e.source)) :=
        eE.isOpen_image_of_subset_source (eE.open_source.inter e.open_source) inter_subset_left
      have heE_atlas := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) x
      have htrans_sm : ContDiffOn ℝ ∞ (e ∘ eE.symm) (eE '' (eE.source ∩ e.source)) :=
        ContMDiffOn.contDiffOn ((contMDiffOn_of_mem_maximalAtlas he).comp
          ((contMDiffOn_symm_of_mem_maximalAtlas heE_atlas).mono fun z hz => by
            rcases hz with ⟨w, hw, rfl⟩; exact eE.map_source hw.1)
          (fun z hz => by rcases hz with ⟨w, hw, rfl⟩; change eE.symm (eE w) ∈ e.source; rw [eE.left_inv hw.1]; exact hw.2))
      have heE_e_sm : ContDiffOn ℝ ∞ (eE ∘ e.symm) (e.target ∩ e.symm ⁻¹' (extInt U ∩ eE.source)) :=
        ContMDiffOn.contDiffOn ((contMDiffOn_of_mem_maximalAtlas heE_atlas).comp
          ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left) (fun _ hz => hz.2.2))
      have hSX_sm : ContDiffOn ℝ ∞ (chartVec eI S.X_self.toFun) eI.target :=
        S.X_self.smooth_chartVec eI (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) w₀)
      have hρ_sm := (contDiffOn_comp_chart_symm le_rfl he hq_sm).contDiffAt (e.open_target.mem_nhds hy)
      have h2 := heE_e_sm.contDiffAt (hO.mem_nhds hyO)
      have h3 := ((htrans_sm.fderiv_of_isOpen hopen_img (by simp)).contDiffAt
        (hopen_img.mem_nhds ⟨x, ⟨mem_chart_source Euc5 x, hx⟩, rfl⟩)).comp y h2
      have heE_x : eE (e.symm y) = eI w₀ := by rw [heE]; rfl
      have h4 := (hSX_sm.contDiffAt (eI.open_target.mem_nhds (by
        change eE (e.symm y) ∈ eI.target; rw [heE_x]; exact eI.map_source (mem_chart_source Euc5 w₀)))).comp y h2
      refine (hρ_sm.smul (h3.clm_apply h4)).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hyO] with z hz
      have hch := SmoothVectorField.chartVec_change X_int_fun heE_atlas he (eE.map_source hz.2.2)
        (by change eE.symm (eE (e.symm z)) ∈ e.source; rw [eE.left_inv hz.2.2]; exact e.map_target hz.1)
      rw [eE.left_inv hz.2.2, e.right_inv hz.1] at hch
      rw [hch]
      have hcv_E : chartVec eE X_int_fun (eE (e.symm z)) =
          q (e.symm z) • chartVec eI S.X_self.toFun (eE (e.symm z)) := by
        let w : CappedInterior U := CappedExt.iotaIntInv U (e.symm z) hz.2.1
        have heE_w : eE (e.symm z) = eI w := by
          rw [heE]; rfl
        have hx_src : (e.symm z).val.1 ∈ (chartAt Euc4 x.val.1).source := by
          have h := hz.2.2; rw [heE] at h; exact h.1
        have hw_eI : w ∈ eI.source := by
          change w ∈ (mkCappedInteriorChart U (chartAt Euc4 w₀.1.1.1)).source
          rw [mkCappedInteriorChart_source]; exact hx_src
        have hch_E := SmoothVectorField.chartVec_change X_int_fun
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) (e.symm z)) heE_atlas
          ((chartAt Euc5 (e.symm z)).map_source (mem_chart_source Euc5 (e.symm z)))
          (by change (chartAt Euc5 (e.symm z)).symm (chartAt Euc5 (e.symm z) (e.symm z)) ∈ eE.source; rw [(chartAt Euc5 (e.symm z)).left_inv (mem_chart_source Euc5 (e.symm z))]; exact hz.2.2)
        have hch_I := SmoothVectorField.chartVec_change S.X_self.toFun
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) w)
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) w₀)
          ((chartAt Euc5 w).map_source (mem_chart_source Euc5 w))
          (by change (chartAt Euc5 w).symm (chartAt Euc5 w w) ∈ eI.source; rw [(chartAt Euc5 w).left_inv (mem_chart_source Euc5 w)]; exact hw_eI)
        have hself_E : chartVec (chartAt Euc5 (e.symm z)) X_int_fun (chartAt Euc5 (e.symm z) (e.symm z)) =
            q (e.symm z) • tangentSpaceCastModel (𝓘(ℝ, Euc 5)) w (S.X_self.toFun w) := by
          rw [chartVec_chartAt_self_cast_5d X_int_fun (e.symm z)]
          have hint : 0 < (e.symm z).val.2 ∧ (e.symm z).val.2 < 1 := hz.2.1
          dsimp only [X_int_fun]
          rw [dite_eq_left hint, ContinuousLinearEquiv.apply_symm_apply]
        have hself_I : chartVec (chartAt Euc5 w) S.X_self.toFun (chartAt Euc5 w w) =
            tangentSpaceCastModel (𝓘(ℝ, Euc 5)) w (S.X_self.toFun w) :=
          chartVec_chartAt_self_cast_5d S.X_self.toFun w
        rw [(chartAt Euc5 (e.symm z)).left_inv (mem_chart_source Euc5 (e.symm z)), hself_E] at hch_E
        rw [(chartAt Euc5 w).left_inv (mem_chart_source Euc5 w), hself_I] at hch_I
        have htr_eq : fderiv ℝ (eE ∘ (chartAt Euc5 (e.symm z)).symm) (chartAt Euc5 (e.symm z) (e.symm z)) =
            fderiv ℝ (eI ∘ (chartAt Euc5 w).symm) (chartAt Euc5 w w) := by
          have hpt : chartAt Euc5 (e.symm z) (e.symm z) = chartAt Euc5 w w := by
            rw [CappedExt.chartAt_apply hU]; rfl
          rw [hpt]
          refine Filter.EventuallyEq.fderiv_eq ?_
          have hO2 : IsOpen ((chartAt Euc5 w).target ∩ (chartAt Euc5 w).symm ⁻¹' eI.source) :=
            (chartAt Euc5 w).continuousOn_symm.isOpen_inter_preimage (chartAt Euc5 w).open_target eI.open_source
          filter_upwards [hO2.mem_nhds ⟨(chartAt Euc5 w).map_source (mem_chart_source Euc5 w), by
            change (chartAt Euc5 w).symm (chartAt Euc5 w w) ∈ eI.source
            rw [(chartAt Euc5 w).left_inv (mem_chart_source Euc5 w)]; exact hw_eI⟩]
            with u hu
          have hu_t : u ∈ (chartAt Euc5 (e.symm z)).target := by
            have hlt : (e.symm z).val.2 < 1 := hz.2.1.2
            change u ∈ (if (e.symm z).val.2 < 1 then CappedExt.mkLoChart U (chartAt Euc4 (e.symm z).val.1)
              else CappedExt.mkHiChart hU (chartAt Euc4 (e.symm z).val.1)).target
            rw [ite_eq_left hlt]
            have hu1 : u ∈ (mkCappedInteriorChart U (chartAt Euc4 w.1.1.1)).target := hu.1
            rw [mkCappedInteriorChart_target] at hu1
            exact ⟨hu1.1, by linarith [hu1.2.1], hu1.2.2⟩
          have hht : (((chartAt Euc5 w).symm u).1.1.2 : ℝ) = (euc4ProdRealIsoEuc5.symm u).2 :=
            mkCappedInteriorChart_symm_height U (chartAt Euc4 w.1.1.1) hu.1
          change eE ((chartAt Euc5 (e.symm z)).symm u) = eI ((chartAt Euc5 w).symm u)
          rw [CappedExt.chartAt_apply hU x, CappedExt.chartAt_symm_val hU (e.symm z) hu_t]
          change euc4ProdRealIsoEuc5 (chartAt Euc4 x.val.1 ((chartAt Euc4 (e.symm z).val.1).symm (euc4ProdRealIsoEuc5.symm u).1), (euc4ProdRealIsoEuc5.symm u).2) =
            euc4ProdRealIsoEuc5 (chartAt Euc4 w₀.1.1.1 (((chartAt Euc5 w).symm u).1.1.1), (((chartAt Euc5 w).symm u).1.1.2 : ℝ))
          rw [hht]
          rfl
        rw [hch_E, heE_w, hch_I, map_smul, htr_eq]
      rw [hcv_E, map_smul]; rfl
    · refine contDiffAt_const (c := (0 : Euc5)) |>.congr_of_eventuallyEq ?_
      have hO : IsOpen (e.target ∩ e.symm ⁻¹' (tsupport (q))ᶜ) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target (isClosed_tsupport _).isOpen_compl
      filter_upwards [hO.mem_nhds ⟨hy, hx_tsupp⟩] with z hz
      have h0 : q (e.symm z) = 0 := image_eq_zero_of_notMem_tsupport hz.2
      have hv0 : X_int_fun (e.symm z) = 0 := by dsimp only [X_int_fun]; split_ifs <;> simp [h0]
      rw [SmoothVectorField.chartVec_eq_raw, hv0, map_zero]; rfl
  let X_int : SmoothVectorField 5 (CappedExt U) :=
    { toFun := X_int_fun
      smooth_chartVec := hXint_sm }
  let X_ext : SmoothVectorField 5 (CappedExt U) :=
    ((verticalExtVF hU).smul (fun z => 1 - q z) (contMDiff_const.sub hq_sm)).add X_int
  have hXint_lie : ∀ {g : CappedExt U → ℝ}, ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g →
      ∀ (z : CappedExt U) (h : 0 < z.val.2 ∧ z.val.2 < 1),
        X_int.lieDeriv g z = q z * S.X_self.lieDeriv (g ∘ CappedExt.iotaInt U) (CappedExt.iotaIntInv U z h) := by
    intro g hg z h
    let w := CappedExt.iotaIntInv U z h
    have hiw : CappedExt.iotaInt U w = z := CappedExt.iotaInt_iotaIntInv U z h
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, ℝ)) w
      ((hg z).mdifferentiableAt (by simp)) ((CappedExt.contMDiff_iotaInt hU w).mdifferentiableAt (by simp))
    rw [hiw, CappedExt.mfderiv_iotaInt_eq_id hU w] at hcomp
    have hpt : mfderivReal 5 (g ∘ CappedExt.iotaInt U) w (S.X_self.toFun w) =
        mfderivReal 5 g z ((tangentSpaceCastModel (𝓘(ℝ, Euc 5)) z).symm
          (tangentSpaceCastModel (𝓘(ℝ, Euc 5)) w (S.X_self.toFun w))) :=
      congrArg (fun L => (L (S.X_self.toFun w) : ℝ)) hcomp
    have hfun_val : X_int_fun z =
        q z • (tangentSpaceCastModel (𝓘(ℝ, Euc 5)) z).symm
          (tangentSpaceCastModel (𝓘(ℝ, Euc 5)) w (S.X_self.toFun w)) := by
      dsimp only [X_int_fun]
      rw [dite_eq_left h, map_smul]
    change mfderivReal 5 g z (X_int_fun z) = q z * mfderivReal 5 (g ∘ CappedExt.iotaInt U) w (S.X_self.toFun w)
    rw [hfun_val, ContinuousLinearMap.map_smul, smul_eq_mul, hpt]
  have hXint_lie_zero : ∀ (g : CappedExt U → ℝ) (z : CappedExt U), z ∉ extInt U → X_int.lieDeriv g z = 0 := by
    intro g z hnot
    have hnot' : ¬ (0 < z.val.2 ∧ z.val.2 < 1) := hnot
    have h0 : X_int_fun z = 0 := dite_eq_right hnot'
    change mfderivReal 5 g z (X_int_fun z) = 0
    rw [h0, ContinuousLinearMap.map_zero]
  have hXcol_F_pos (z : CappedExt U) (hz : z ∈ extBot S C ∪ extTop S C) :
      0 < (verticalExtVF hU).lieDeriv (FExt S C) z := by
    rw [(verticalExtVF_lieDeriv_on_collar S C hz).2]
    linarith [collarOsc_deriv_t_ge z.val_snd_gt z.val_snd_lt (C.hβ_bound (rExt S z))]
  have hFcomp : FExt S C ∘ CappedExt.iotaInt U = S.F_self ∘ Subtype.val := funext (FExt_iotaInt S C)
  have hsplit (z : CappedExt U) (hz : z ∈ extInt U) :
      X_ext.lieDeriv (FExt S C) z = (1 - q z) * (verticalExtVF hU).lieDeriv (FExt S C) z +
        q z * S.X_self.lieDeriv (S.F_self ∘ Subtype.val) (CappedExt.iotaIntInv U z hz) := by
    dsimp only [X_ext]
    rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, hXint_lie hF_sm z hz, hFcomp]
  have hzero (z : CappedExt U) (hz : q z = 0) :
      X_ext.toFun z = (verticalExtVF hU).toFun z := by
    change (1 - q z) • (verticalExtVF hU).toFun z + X_int_fun z = _
    unfold X_int_fun
    split_ifs <;> simp [hz]
  have hbase (z : CappedExt U) : 0 ≤ (1 - q z) * (verticalExtVF hU).lieDeriv (FExt S C) z := by
    by_cases h : q z = 1
    · simp [h]
    · exact mul_nonneg (sub_nonneg.mpr (hq z).2) (hXcol_F_pos z (hq_col z h)).le
  refine ⟨X_ext, ?_, ?_, hcrit_to_int, hcrit_int, ?_, hzero⟩
  · intro z
    by_cases hz : z ∈ extInt U
    · rw [hsplit z hz]
      exact add_nonneg (hbase z) (mul_nonneg (hq z).1 (S.X_self_nn _))
    · have hqz : q z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hq_int h))
      unfold SmoothVectorField.lieDeriv
      rw [hzero z hqz]
      exact (hXcol_F_pos z (hq_col z (hqz.trans_ne zero_ne_one))).le
  · intro z
    refine ⟨not_isCriticalPt_of_lieDeriv_pos, fun hreg => ?_⟩
    by_cases hz : z ∈ extInt U
    · rw [hsplit z hz]
      by_cases hqz : q z = 0
      · simp only [hqz, sub_zero, one_mul, zero_mul, add_zero]
        exact hXcol_F_pos z (hq_col z (hqz.trans_ne zero_ne_one))
      · apply add_pos_of_nonneg_of_pos (hbase z)
        refine mul_pos (lt_of_le_of_ne (hq z).1 (Ne.symm hqz)) ((S.X_self_pos _).mpr ?_)
        intro hc
        apply hreg
        have h := (hcrit_int _).mpr hc
        have hz' : 0 < z.val.2 ∧ z.val.2 < 1 := hz
        exact CappedExt.iotaInt_iotaIntInv U z hz' ▸ h
    · have hqz : q z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hq_int h))
      unfold SmoothVectorField.lieDeriv
      rw [hzero z hqz]
      exact hXcol_F_pos z (hq_col z (hqz.trans_ne zero_ne_one))
  · intro z hz
    have hz' : 0 < z.val.2 ∧ z.val.2 < 1 := hz
    change (1 - q z) • (verticalExtVF hU).toFun z + X_int_fun z = _
    unfold X_int_fun
    rw [dite_eq_left hz']

/-- The cap formulas preserve interior critical points and create none on the caps. -/
theorem FExt_critical_points (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) :
    let _ := CappedExt.chartedSpace hU
    let _ := CappedExt.isManifold hU
    (∀ z : CappedExt U, IsCriticalPt 5 (FExt S C) z →
      ∃ w : CappedInterior U, z = CappedExt.iotaInt U w ∧ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w) ∧
    (∀ w : CappedInterior U, IsCriticalPt 5 (FExt S C) (CappedExt.iotaInt U w) ↔
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) w) := by
  intro _ _
  have hF_sm := (contMDiff_rExt_and_FExt S C).2
  have hcrit_int : ∀ w : CappedInterior U,
      IsCriticalPt 5 (FExt S C) (CappedExt.iotaInt U w) ↔ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := fun w => by
    rw [← mfderivReal_eq_zero_iff 5, ← mfderivReal_eq_zero_iff 5]
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, ℝ)) w
      ((hF_sm (CappedExt.iotaInt U w)).mdifferentiableAt (by simp))
      ((CappedExt.contMDiff_iotaInt hU w).mdifferentiableAt (by simp))
    have hfun : (FExt S C) ∘ (CappedExt.iotaInt U) = S.F_self ∘ Subtype.val := funext (FExt_iotaInt S C)
    rw [hfun, CappedExt.mfderiv_iotaInt_eq_id hU w] at hcomp
    have hpt : ∀ v : Euc5, mfderivReal 5 (S.F_self ∘ Subtype.val) w v =
        mfderivReal 5 (FExt S C) (CappedExt.iotaInt U w) v := fun v =>
      congrArg (fun L => (L v : ℝ)) hcomp
    constructor <;> intro h <;> ext v
    · rw [hpt v]; exact congrArg (fun L => L v) h
    · rw [← hpt v]; exact congrArg (fun L => L v) h
  have hreg_collar : ∀ z ∈ extBot S C ∪ extTop S C, ¬ IsCriticalPt 5 (FExt S C) z := fun z hz => by
    have hv := (verticalExtVF_lieDeriv_on_collar S C hz).2
    have hpos : 0 < (verticalExtVF hU).lieDeriv (FExt S C) z := by
      rw [hv]; linarith [collarOsc_deriv_t_ge z.val_snd_gt z.val_snd_lt (C.hβ_bound (rExt S z))]
    exact not_isCriticalPt_of_lieDeriv_pos hpos
  have hcrit_to_int : ∀ z : CappedExt U, IsCriticalPt 5 (FExt S C) z →
      ∃ w : CappedInterior U, z = CappedExt.iotaInt U w ∧ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := by
    intro z hcz
    have hz_n0 : ¬ z.val.2 ≤ 0 := fun h0 => hreg_collar z (Or.inl (Or.inl h0)) hcz
    have hz_n1 : ¬ 1 ≤ z.val.2 := fun h1 => hreg_collar z (Or.inr (Or.inl h1)) hcz
    have hz_int : 0 < z.val.2 ∧ z.val.2 < 1 := ⟨lt_of_not_ge hz_n0, lt_of_not_ge hz_n1⟩
    refine ⟨CappedExt.iotaIntInv U z hz_int, (CappedExt.iotaInt_iotaIntInv U z hz_int).symm, ?_⟩
    exact (hcrit_int _).mp (by rwa [CappedExt.iotaInt_iotaIntInv])
  exact ⟨hcrit_to_int, hcrit_int⟩

/-- The vertical cap field is tangent to the radius fibres and strictly increases height. -/
theorem verticalExtVF_zero_radius_and_pos_height (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) (z : CappedExt U)
    (hz : z.val.2 ≤ 0 ∨ 1 ≤ z.val.2) :
    let _ := CappedExt.chartedSpace hU
    let _ := CappedExt.isManifold hU
    (verticalExtVF hU).lieDeriv (rExt S) z = 0 ∧
      0 < (verticalExtVF hU).lieDeriv (FExt S C) z := by
  intro _ _
  have hm : z ∈ extBot S C ∪ extTop S C := hz.imp Or.inl Or.inl
  obtain ⟨hr, hf⟩ := verticalExtVF_lieDeriv_on_collar S C hm
  refine ⟨hr, ?_⟩
  rw [hf]
  linarith [collarOsc_deriv_t_ge z.val_snd_gt z.val_snd_lt (C.hβ_bound (rExt S z))]

/-- A smooth ascent field on the extended cylinder, vertical on both exterior caps. -/
theorem exists_extended_capped_ascent_field_5d (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C : BoundedSpreadPure23Collar5D S) :
    let _ := CappedExt.chartedSpace hU
    let _ := CappedExt.isManifold hU
    ∃ X : SmoothVectorField 5 (CappedExt U),
      (∀ z, 0 ≤ X.lieDeriv (FExt S C) z) ∧
      (∀ z, 0 < X.lieDeriv (FExt S C) z ↔ ¬ IsCriticalPt 5 (FExt S C) z) ∧
      (∀ z : CappedExt U, z.val.2 ≤ 0 ∨ 1 ≤ z.val.2 →
        X.lieDeriv (rExt S) z = 0) := by
  classical
  intro _ _
  let _ : SigmaCompactSpace (CappedExt U) := CappedExt.sigmaCompactSpace hU
  let V : Bool → Set (CappedExt U) := fun b =>
    if b then extBot S C ∪ extTop S C else extInt U
  have hV : ∀ b, IsOpen (V b) := fun b => by
    cases b
    · exact isOpen_extInt U
    · exact (isOpen_extBot S C).union (isOpen_extTop S C)
  have hcov : univ ⊆ ⋃ b, V b := fun z _ => by
    by_cases h0 : z.val.2 ≤ 0
    · exact mem_iUnion.mpr ⟨true, Or.inl (Or.inl h0)⟩
    · by_cases h1 : z.val.2 < 1
      · exact mem_iUnion.mpr ⟨false, ⟨lt_of_not_ge h0, h1⟩⟩
      · exact mem_iUnion.mpr ⟨true, Or.inr (Or.inl (le_of_not_gt h1))⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Euc5))
    (M := CappedExt U) isClosed_univ V hV hcov
  have hsum (z : CappedExt U) : ρ true z + ρ false z = 1 := by
    have h := ρ.sum_eq_one (mem_univ z)
    rwa [finsum_eq_sum_of_fintype, Fintype.sum_bool] at h
  have hvals (z : CappedExt U) : ρ false z ∈ Icc (0 : ℝ) 1 :=
    ⟨ρ.nonneg false z, by linarith [hsum z, ρ.nonneg true z]⟩
  have hsub : tsupport (ρ false) ⊆ extInt U := hρ false
  have hcol (z : CappedExt U) (hz : ρ false z ≠ 1) : z ∈ extBot S C ∪ extTop S C := by
    by_contra hno
    have hz0 : ρ true z = 0 := image_eq_zero_of_notMem_tsupport fun h => hno (hρ true h)
    exact hz (by linarith [hsum z])
  obtain ⟨X, hnn, hpos, _, _, _, hzero⟩ :=
    exists_cap_ascent_field_5d S C (ρ false) (ρ false).contMDiff hvals hsub hcol
  refine ⟨X, hnn, hpos, fun z hz => ?_⟩
  have hno : z ∉ extInt U := fun hz' => hz.elim (not_le_of_gt hz'.1) (not_le_of_gt hz'.2)
  have hρz : ρ false z = 0 := image_eq_zero_of_notMem_tsupport fun h => hno (hsub h)
  have hv := (verticalExtVF_zero_radius_and_pos_height S C z hz).1
  unfold SmoothVectorField.lieDeriv at hv ⊢
  rw [hzero z hρz]
  exact hv

end CapFunctions


section ObstacleFlow

/-- Smooth complete cutoffs indexed by the integer radius exhaustion. Whenever a segment
avoids the obstacle and its starting radius leaves room for the spread bound, the cutoff
has unit height speed and agrees with every other sufficiently large cutoff. -/
structure BoundedSpreadObstacleFlow5D
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    (F r : X → ℝ) (V : SmoothVectorField 5 X) (Obs : Set X) (a b L : ℝ)
    (cut : ℕ → ℝ) where
  Y : ℕ → SmoothVectorField 5 X
  W : ℕ → Set X
  Φ : ℕ → ℝ → X → X
  open_W : ∀ n, IsOpen (W n)
  mem_W : ∀ (n : ℕ) x, r x ≤ cut n → F x ∈ Icc a b → x ∉ Obs → x ∈ W n
  collinear : ∀ n x, x ∈ W n → (Y n).toFun x = (V.lieDeriv F x)⁻¹ • V.toFun x
  zero : ∀ n x, Φ n 0 x = x
  add : ∀ n s t x, Φ n s (Φ n t x) = Φ n (s + t) x
  smooth : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (uncurry (Φ n))
  integralCurve : ∀ n x, (Y n).IsIntegralCurve (fun t => Φ n t x) univ
  spread : ∀ n s t x, |r (Φ n t x) - r (Φ n s x)| ≤ L
  segment : ∀ (n : ℕ) x t, r x + L ≤ cut n → F x ∈ Icc a b → F x + t ∈ Icc a b →
    (∀ u ∈ uIcc 0 t, Φ n u x ∉ Obs) →
    ∀ u ∈ uIcc 0 t, F (Φ n u x) = F x + u ∧ Φ n u x ∈ W n
  agree : ∀ (i j : ℕ) x t, r x + L ≤ cut i → r x + L ≤ cut j →
    F x ∈ Icc a b → F x + t ∈ Icc a b →
    (∀ u ∈ uIcc 0 t, Φ i u x ∉ Obs) → ∀ u ∈ uIcc 0 t, Φ i u x = Φ j u x

/-- Compact radius sublevels and uniform spread give compatible normalized flows
on all segments that avoid an open obstacle. -/
theorem exists_boundedSpread_obstacle_avoiding_flow_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r : X → ℝ} {a b L : ℝ} {Obs : Set X}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (V : SmoothVectorField 5 X) (hL : 0 ≤ L)
    (hspread : ∀ s t, s ≤ t → ∀ γ : ℝ → X, IsPosCollinearCurveBS V γ s t →
      |r (γ t) - r (γ s)| ≤ L)
    (hK : ∀ B : ℝ, IsCompact {x : X | r x ≤ B ∧ F x ∈ Icc a b})
    (hObs : IsOpen Obs) (cut : ℕ → ℝ)
    (hpos : ∀ x, F x ∈ Icc a b → x ∉ Obs → 0 < V.lieDeriv F x) :
    Nonempty (BoundedSpreadObstacleFlow5D F r V Obs a b L cut) := by
  classical
  have hex (n : ℕ) := exists_compact_normalized_flow_of_boundedSpread_5d (r := r)
    (B := cut n) (a := a) (b := b) (Obs := Obs) hF V hL hspread
    (by
      convert (hK (cut n)).diff hObs using 1
      ext x
      simp only [mem_ofPred_eq, Set.mem_sdiff]
      tauto) (fun x _ => hpos x)
  choose Y_N W_N Φ_N hW_open hKW hcol hΦN0 hΦN_add hΦN_sm hcurve hspread_N hseg using hex
  refine ⟨{
    Y := Y_N
    W := W_N
    Φ := Φ_N
    open_W := hW_open
    mem_W := hKW
    collinear := hcol
    zero := hΦN0
    add := hΦN_add
    smooth := hΦN_sm
    integralCurve := hcurve
    spread := hspread_N
    segment := hseg
    agree := ?_ }⟩
  intro i j z t hi hj hFz hFt havoid
  let γ : ℝ → X := fun u => Φ_N i u z
  have hγ : Continuous γ := (hΦN_sm i).continuous.comp (continuous_id.prodMk continuous_const)
  let times : Set ℝ := γ ⁻¹' (W_N i ∩ W_N j)
  have hV : IsOpen times := ((hW_open i).inter (hW_open j)).preimage hγ
  have hsub : Set.uIcc 0 t ⊆ times := by
    intro u hu
    obtain ⟨hf, hw⟩ := hseg i z t hi hFz hFt havoid u hu
    have hr := (abs_le.mp (hspread_N i 0 u z)).2
    rw [hΦN0] at hr
    have hFu : F (Φ_N i u z) ∈ Set.Icc a b := by
      rw [hf]
      rcases le_total 0 t with ht | ht
      · rw [Set.uIcc_of_le ht] at hu
        exact ⟨by linarith [hu.1, hFz.1, hFt.1], by linarith [hu.2, hFz.2, hFt.2]⟩
      · rw [Set.uIcc_of_ge ht] at hu
        exact ⟨by linarith [hu.1, hFt.1], by linarith [hu.2, hFz.2]⟩
    exact ⟨hw, hKW j _ (by linarith) hFu (havoid u hu)⟩
  let lo : ℝ := min 0 t
  let hi : ℝ := max 0 t
  obtain ⟨r₁, hr₁, hr₁V⟩ := Metric.isOpen_iff.mp hV lo (hsub ⟨le_rfl, min_le_max⟩)
  obtain ⟨r₂, hr₂, hr₂V⟩ := Metric.isOpen_iff.mp hV hi (hsub ⟨min_le_max, le_rfl⟩)
  have hI : Set.Ioo (lo - r₁) (hi + r₂) ⊆ times := by
    intro u hu
    rcases lt_or_ge u lo with h | h
    · apply hr₁V
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h.le)]
      linarith [hu.1]
    · rcases le_or_gt u hi with h' | h'
      · exact hsub ⟨h, h'⟩
      · apply hr₂V
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h')]
        linarith [hu.2]
  have hc₁ : (Y_N j).IsIntegralCurve γ (Set.Ioo (lo - r₁) (hi + r₂)) := by
    refine ⟨hγ.continuousOn, fun u hu e he hs => ?_⟩
    have hv : γ u ∈ W_N i ∩ W_N j := hI hu
    have hvec : (Y_N j).toFun (γ u) = (Y_N i).toFun (γ u) := by
      rw [hcol j _ hv.2, hcol i _ hv.1]
    have hc : chartVec e (Y_N j).toFun (e (γ u)) = chartVec e (Y_N i).toFun (e (γ u)) := by
      unfold chartVec
      rw [e.left_inv hs, hvec]
    rw [hc]
    exact (hcurve i z).2 u (Set.mem_univ u) e he hs
  have hc₂ : (Y_N j).IsIntegralCurve (fun u => Φ_N j u z) (Set.Ioo (lo - r₁) (hi + r₂)) :=
    ⟨(hcurve j z).1.mono (Set.subset_univ _), fun u _ => (hcurve j z).2 u (Set.mem_univ u)⟩
  have htime : Set.uIcc 0 t ⊆ Set.Ioo (lo - r₁) (hi + r₂) :=
    fun _ hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact fun u hu => (Y_N j).integralCurve_unique_of_Ioo (htime Set.left_mem_uIcc) hc₁ hc₂
    (by dsimp [γ]; rw [hΦN0, hΦN0]) u (htime hu)

end ObstacleFlow


section AdaptedStrip

structure AdaptedMorse2StripData5D
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    (F r_sm : X → ℝ) (slabCut δ_wall : ℕ → ℝ) (a v b : ℝ) where
  X_glob : SmoothVectorField 5 X
  spreadBound : ℝ
  spreadBound_nonneg : 0 ≤ spreadBound
  X_glob_spread : ∀ s t, s ≤ t → ∀ γ : ℝ → X, IsPosCollinearCurveBS X_glob γ s t →
    |r_sm (γ t) - r_sm (γ s)| ≤ spreadBound
  X_glob_nonneg : ∀ w, a ≤ F w → F w ≤ b → 0 ≤ X_glob.lieDeriv F w
  X_glob_pos_iff : ∀ w, a ≤ F w → F w ≤ b → (0 < X_glob.lieDeriv F w ↔ ¬ IsCriticalPt 5 F w)
  slabOf : CritInStrip5D F a b → ℕ
  slabOf_mem : ∀ p, p.1 ∈ wallFreeSlabOn r_sm slabCut δ_wall (slabOf p)
  slabOf_fin : ∀ m : ℕ, {p : CritInStrip5D F a b | slabOf p ≤ m}.Finite
  φ : CritInStrip5D F a b → OpenPartialHomeomorph X Euc5
  φ_src : ∀ p, p.1 ∈ (φ p).source
  φ_zero : ∀ p, φ p p.1 = 0
  φ_sm : ∀ p, ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ p) (φ p).source
  φ_symm_sm : ∀ p, ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ p).symm (φ p).target
  φ_quad : ∀ p, ∀ y ∈ (φ p).target, F ((φ p).symm y) = v + morseQuad 2 5 y
  R : CritInStrip5D F a b → ℝ
  R_pos : ∀ p, 0 < R p
  R_sq_lt : ∀ p, R p ^ 2 < min (v - a) (b - v) / 4
  cbR_sub_tgt : ∀ p, Metric.closedBall (0 : Euc5) (R p) ⊆ (φ p).target
  BR_sub_slab : ∀ p, (φ p).symm '' Metric.closedBall (0 : Euc5) (R p) ⊆
    wallFreeSlabOn r_sm slabCut δ_wall (slabOf p)
  BR_near : ∀ p, ∀ z ∈ (φ p).symm '' Metric.closedBall (0 : Euc5) (R p),
    |r_sm z - r_sm p.1| ≤ 1 / 8
  BR_disj : Pairwise (fun p₁ p₂ : CritInStrip5D F a b =>
    Disjoint ((φ p₁).symm '' Metric.closedBall (0 : Euc5) (R p₁))
      ((φ p₂).symm '' Metric.closedBall (0 : Euc5) (R p₂)))
  X_glob_morse : ∀ p, ∀ y ∈ Metric.closedBall (0 : Euc5) (R p / 2),
    chartVec (φ p) X_glob.toFun y = morseGradVec 2 5 y
  ε : CritInStrip5D F a b → ℝ
  ε_pos : ∀ p, 0 < ε p
  ε_le_gap : ∀ p, ε p ≤ min (v - a) (b - v) / 4000
  ε_le_near : ∀ p q, slabOf q ≤ slabOf p + 4 → ε p ≤ R q ^ 2 / 1000

lemma AdaptedMorse2StripData5D.ε_le_R
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) (p : CritInStrip5D F a b) :
    D.ε p ≤ D.R p ^ 2 / 1000 :=
  D.ε_le_near p p (by omega)

lemma AdaptedMorse2StripData5D.BR_sub_int_strip
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) {y : Euc5} (hy : y ∈ Metric.closedBall (0 : Euc5) (D.R p)) :
    a < F ((D.φ p).symm y) ∧ F ((D.φ p).symm y) < b := by
  have hy_tgt : y ∈ (D.φ p).target := D.cbR_sub_tgt p hy
  rw [D.φ_quad p y hy_tgt, morseQuad_eq_pos_sub_neg]
  have hny : ‖y‖ ≤ D.R p := mem_closedBall_zero_iff.mp hy
  have hysq : ‖y‖ ^ 2 ≤ D.R p ^ 2 := by nlinarith [norm_nonneg y, D.R_pos p]
  have hsum : negNormSq 2 5 y + posNormSq 2 5 y = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
    simp [negNormSq, posNormSq, Finset.sum_filter, Fin.sum_univ_five, Real.norm_eq_abs]
    ring
  have hneg_nn : 0 ≤ negNormSq 2 5 y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos_nn : 0 ≤ posNormSq 2 5 y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hRlt := D.R_sq_lt p
  have h1 : D.R p ^ 2 < (v - a) / 4 := lt_of_lt_of_le hRlt (by linarith [min_le_left (v - a) (b - v)])
  have h2 : D.R p ^ 2 < (b - v) / 4 := lt_of_lt_of_le hRlt (by linarith [min_le_right (v - a) (b - v)])
  constructor <;> linarith


set_option maxHeartbeats 700000 in
theorem exists_boundedSpread_adapted_morse2_strip_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {X_vf : SmoothVectorField 5 X}
    {L : ℝ} (hL : 0 ≤ L)
    (hspread : ∀ s t, s ≤ t → ∀ γ : ℝ → X, IsPosCollinearCurveBS X_vf γ s t →
      |r_sm (γ t) - r_sm (γ s)| ≤ L)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    (hX_nn : ∀ w, 0 ≤ X_vf.lieDeriv F w)
    (hX_pos : ∀ w, ¬ IsCriticalPt 5 F w → 0 < X_vf.lieDeriv F w)
    (hcrit_val : ∀ p : X, a ≤ F p → F p ≤ b → IsCriticalPt 5 F p → F p = v)
    (hcrit_wallFree : ∀ p : X, a ≤ F p → F p ≤ b → IsCriticalPt 5 F p →
      ∀ k : ℕ, δ_wall k < |r_sm p - slabCut k|)
    (hcrit_fin : ∀ B : ℝ, {p : X | r_sm p ≤ B ∧ a ≤ F p ∧ F p ≤ b ∧ IsCriticalPt 5 F p}.Finite)
    (hcrit_morse2 : ∀ p : X, a ≤ F p → F p ≤ b → IsCriticalPt 5 F p →
      ∃ φ : OpenPartialHomeomorph X Euc5,
        p ∈ φ.source ∧ φ p = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, F (φ.symm y) = F p + morseQuad 2 5 y) :
    ∃ D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b, D.spreadBound = 2 * L + 1 / 4 := by
  classical
  have hgap_pos : 0 < min (v - a) (b - v) := lt_min (by linarith) (by linarith)
  let I := CritInStrip5D F a b
  have hlevel (p : I) : F p.1 = v := hcrit_val p.1 p.2.1 p.2.2.1 p.2.2.2
  choose φ hsrc hzero hφ hφs hquad using
    (fun p : I => hcrit_morse2 p.1 p.2.1 p.2.2.1 p.2.2.2)
  have hfin (B : ℝ) : {p : I | r_sm p.1 ≤ B}.Finite := by
    apply ((hcrit_fin B).preimage Subtype.val_injective.injOn).subset
    exact fun p hp => ⟨hp, p.2.1, p.2.2.1, p.2.2.2⟩
  obtain ⟨Y, ρ, hρ, hρtgt, hbdisj, _, hmodel, hYspread, hYnn, hYpos, _⟩ :=
    exists_boundedSpread_adapted_morse_field_5d (p := (Subtype.val : I → X))
      Subtype.val_injective hF_sm hr_sm.continuous hfin X_vf 2 hlevel (fun p => p.2.2.2)
      hX_nn hX_pos hspread φ hsrc hzero hφ hφs
      (fun p y hy => by rw [← hlevel p]; exact hquad p y hy)
  let slabOf : I → ℕ := fun p =>
    (exists_wallFreeSlabOn_of_no_wall hslab_unbdd (hcrit_wallFree p.1 p.2.1 p.2.2.1 p.2.2.2)).choose
  have hslabOf_mem : ∀ p : CritInStrip5D F a b,
      p.1 ∈ wallFreeSlabOn r_sm slabCut δ_wall (slabOf p) := fun p =>
    (exists_wallFreeSlabOn_of_no_wall hslab_unbdd (hcrit_wallFree p.1 p.2.1 p.2.2.1 p.2.2.2)).choose_spec
  have hslabOf_fin : ∀ m : ℕ, {p : CritInStrip5D F a b | slabOf p ≤ m}.Finite := fun m => by
    have hsub : Subtype.val '' {p : CritInStrip5D F a b | slabOf p ≤ m} ⊆
        {x : X | r_sm x ≤ slabCut m ∧ a ≤ F x ∧ F x ≤ b ∧ IsCriticalPt 5 F x} := by
      rintro _ ⟨p, hp, rfl⟩
      have h1 : r_sm p.1 < slabCut (slabOf p) := wallFreeSlabOn_lt_slabCut hδ_pos (hslabOf_mem p)
      exact ⟨h1.le.trans (hslab_mono.monotone hp), p.2.1, p.2.2.1, p.2.2.2⟩
    exact ((hcrit_fin (slabCut m)).subset hsub).of_finite_image (Subtype.val_injective.injOn)

  have hsmall (p : I) : ∃ R : ℝ, 0 < R ∧ R ≤ ρ p ∧
      R ^ 2 < min (v - a) (b - v) / 4 ∧
      (φ p).symm '' Metric.closedBall (0 : Euc5) R ⊆
        wallFreeSlabOn r_sm slabCut δ_wall (slabOf p) ∩ {x | |r_sm x - r_sm p.1| < 1 / 8} := by
    have hopen := (isOpen_wallFreeSlabOn hr_sm.continuous slabCut δ_wall (slabOf p)).inter
      (isOpen_lt ((hr_sm.continuous.sub continuous_const).abs) continuous_const :
        IsOpen {x | |r_sm x - r_sm p.1| < 1 / 8})
    have h0tgt : (0 : Euc5) ∈ (φ p).target := hzero p ▸ (φ p).map_source (hsrc p)
    have h0mem : (φ p).symm 0 ∈ wallFreeSlabOn r_sm slabCut δ_wall (slabOf p) ∩
        {x | |r_sm x - r_sm p.1| < 1 / 8} := by
      rw [← hzero p, (φ p).left_inv (hsrc p)]
      exact ⟨hslabOf_mem p, by dsimp; norm_num⟩
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp
      ((φ p).continuousOn_symm.isOpen_inter_preimage (φ p).open_target hopen)
      (0 : Euc5) ⟨h0tgt, h0mem⟩
    let R := min (ρ p) (min (d / 2) (Real.sqrt (min (v - a) (b - v) / 4) / 2))
    have hR : 0 < R := lt_min (hρ p) (lt_min (half_pos hd) (half_pos (Real.sqrt_pos.2 (by positivity))))
    refine ⟨R, hR, min_le_left _ _, ?_, ?_⟩
    · have hu : R ≤ Real.sqrt (min (v - a) (b - v) / 4) / 2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hsq := Real.sq_sqrt (show 0 ≤ min (v - a) (b - v) / 4 by positivity)
      nlinarith [sq_nonneg (Real.sqrt (min (v - a) (b - v) / 4) / 2 - R)]
    · rintro _ ⟨y, hy, rfl⟩
      have hu : R ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
      exact (hball (Metric.closedBall_subset_ball (by linarith : R < d) hy)).2
  choose R_p hRpos hRle hRsq hRslab using hsmall
  let nearFin : ℕ → Finset (CritInStrip5D F a b) := fun m => (hslabOf_fin (m + 4)).toFinset
  let ε_slab : ℕ → ℝ := fun m =>
    if h : (nearFin m).Nonempty then
      min (min (v - a) (b - v) / 4000) ((nearFin m).inf' h fun q => R_p q ^ 2 / 1000)
    else min (v - a) (b - v) / 4000
  let ε_p : CritInStrip5D F a b → ℝ := fun p => ε_slab (slabOf p)
  have hε_pos : ∀ p, 0 < ε_p p := fun p => by
    dsimp only [ε_p, ε_slab]
    split_ifs with h
    · refine lt_min (by positivity) ((Finset.lt_inf'_iff h).mpr fun q _ => ?_)
      have hR := hRpos q
      positivity
    · positivity
  have hε_gap : ∀ p, ε_p p ≤ min (v - a) (b - v) / 4000 := fun p => by
    dsimp only [ε_p, ε_slab]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hε_near : ∀ p q, slabOf q ≤ slabOf p + 4 → ε_p p ≤ R_p q ^ 2 / 1000 := fun p q hle => by
    have hq_mem : q ∈ nearFin (slabOf p) := (hslabOf_fin (slabOf p + 4)).mem_toFinset.mpr hle
    have hne : (nearFin (slabOf p)).Nonempty := ⟨q, hq_mem⟩
    dsimp only [ε_p, ε_slab]
    simp only [hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.inf'_le (fun r => R_p r ^ 2 / 1000) hq_mem)
  exact ⟨{
    X_glob := Y
    spreadBound := 2 * L + 1 / 4
    spreadBound_nonneg := by positivity
    X_glob_spread := hYspread
    X_glob_nonneg := fun w _ _ => hYnn w
    X_glob_pos_iff := fun w _ _ => hYpos w
    slabOf := slabOf
    slabOf_mem := hslabOf_mem
    slabOf_fin := hslabOf_fin
    φ := φ
    φ_src := hsrc
    φ_zero := hzero
    φ_sm := hφ
    φ_symm_sm := hφs
    φ_quad := fun p y hy => by rw [← hlevel p]; exact hquad p y hy
    R := R_p
    R_pos := hRpos
    R_sq_lt := hRsq
    cbR_sub_tgt := fun p => (Metric.closedBall_subset_closedBall (hRle p)).trans (hρtgt p)
    BR_sub_slab := fun p _ hz => (hRslab p hz).1
    BR_near := fun p _ hz => (show |r_sm _ - r_sm p.1| < 1 / 8 from (hRslab p hz).2).le
    BR_disj := fun p q hne => (hbdisj hne).mono
      (Set.image_mono (Metric.closedBall_subset_closedBall (hRle p)))
      (Set.image_mono (Metric.closedBall_subset_closedBall (hRle q)))
    X_glob_morse := fun p y hy => hmodel p y
      (Metric.closedBall_subset_closedBall (by linarith [hRle p]) hy)
    ε := ε_p
    ε_pos := hε_pos
    ε_le_gap := hε_gap
    ε_le_near := hε_near }, rfl⟩

end AdaptedStrip

lemma AdaptedMorse2StripData5D.lieDeriv_eq_two_norm_sq
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) {y : Euc5} (hy : y ∈ Metric.closedBall (0 : Euc5) (D.R p / 2)) :
    D.X_glob.lieDeriv F ((D.φ p).symm y) = 2 * ‖y‖ ^ 2 := by
  have hy_tgt : y ∈ (D.φ p).target :=
    D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) hy)
  set z : X := (D.φ p).symm y
  have hsrc : z ∈ (D.φ p).source := (D.φ p).map_target hy_tgt
  have hright : (D.φ p) z = y := (D.φ p).right_inv hy_tgt
  have hF_diff : MDifferentiableAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F z :=
    (hF_sm z).mdifferentiableAt (by simp)
  have hφ_diff : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (D.φ p) z :=
    ((D.φ_sm p).contMDiffAt ((D.φ p).open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  have hφs_diff : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (D.φ p).symm (D.φ p z) := by
    rw [hright]
    exact ((D.φ_symm_sm p).contMDiffAt ((D.φ p).open_target.mem_nhds hy_tgt)).mdifferentiableAt (by simp)
  have hcomp_id : (F ∘ (D.φ p).symm) ∘ D.φ p =ᶠ[𝓝 z] F := by
    filter_upwards [(D.φ p).open_source.mem_nhds hsrc] with w hw
    simp only [Function.comp_apply, (D.φ p).left_inv hw]
  have hF_val_eq : ((F ∘ (D.φ p).symm) ∘ D.φ p) z = F z := by
    simp only [Function.comp_apply, (D.φ p).left_inv hsrc]
  have hcomp_mfd : mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ((F ∘ (D.φ p).symm) ∘ D.φ p) z =
      (mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) (F ∘ (D.φ p).symm) (D.φ p z)).comp
        (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (D.φ p) z) :=
    mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, ℝ)) z
      (by
        have hF' : MDifferentiableAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F ((D.φ p).symm (D.φ p z)) := by
          rw [(D.φ p).left_inv hsrc]; exact hF_diff
        exact hF'.comp (D.φ p z) hφs_diff)
      hφ_diff
  have heq_apply : (mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F z (D.X_glob.toFun z) : ℝ) =
      (mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) (F ∘ (D.φ p).symm) (D.φ p z)
        (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (D.φ p) z (D.X_glob.toFun z)) : ℝ) := by
    have h1 := congrArg (fun L => (L (D.X_glob.toFun z) : ℝ)) (hcomp_id.mfderiv_eq (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, ℝ)))
    -- Note `tangentSpaceCast 𝓘(ℝ, ℝ)` on `ℝ` is literally the identity map!
    change (mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ((F ∘ (D.φ p).symm) ∘ D.φ p) z (D.X_glob.toFun z) : ℝ) =
      (mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F z (D.X_glob.toFun z) : ℝ) at h1
    rw [← h1, hcomp_mfd, ContinuousLinearMap.comp_apply]
  have hmf_to_fd : ∀ w : Euc5, w ∈ (D.φ p).target →
      mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) (F ∘ (D.φ p).symm) w = fderiv ℝ (F ∘ (D.φ p).symm) w := by
    intro w hw
    have hm : MDifferentiableAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) (F ∘ (D.φ p).symm) w :=
      ((hF_sm ((D.φ p).symm w)).mdifferentiableAt (by simp)).comp w
        (((D.φ_symm_sm p).contMDiffAt ((D.φ p).open_target.mem_nhds hw)).mdifferentiableAt (by simp))
    ext u
    simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]
    rfl
  have hev : (F ∘ (D.φ p).symm) =ᶠ[𝓝 y] fun w => v + morseQuad 2 5 w := by
    filter_upwards [(D.φ p).open_target.mem_nhds hy_tgt] with w hw
    exact D.φ_quad p w hw
  have hq_diff : DifferentiableAt ℝ (morseQuad 2 5) y := by
    rw [show morseQuad 2 5 = fun w => posNormSq 2 5 w - negNormSq 2 5 w from
      funext (morseQuad_eq_pos_sub_neg 2 5)]
    exact ((hasFDerivAt_posNormSq 2 5 y).sub (hasFDerivAt_negNormSq 2 5 y)).differentiableAt
  change (mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F z (D.X_glob.toFun z) : ℝ) = 2 * ‖y‖ ^ 2
  rw [heq_apply, hmf_to_fd (D.φ p z) (hright.symm ▸ hy_tgt), hright, hev.fderiv_eq,
    (hq_diff.hasFDerivAt.const_add v).fderiv]
  change fderiv ℝ (morseQuad 2 5) y (chartVec (D.φ p) D.X_glob.toFun y) = 2 * ‖y‖ ^ 2
  rw [D.X_glob_morse p y hy, fderiv_morseQuad_morseGradVec]

section ObstacleAvoidingFlow5D

/-- Open obstacle union `⋃ p, (φ p).symm '' ball 0 (√(ε p / 4))` containing every critical point
in `[a, b]` and strictly contained in the interior of every standard 2-handle `H2_raw p`. -/
def obsSet
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) : Set X :=
  ⋃ p : CritInStrip5D F a b, (D.φ p).symm '' Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4))

/-- Closed obstacle union `⋃ p, (φ p).symm '' closedBall 0 (√(ε p / 4))`. -/
def clObsSet
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) : Set X :=
  ⋃ p : CritInStrip5D F a b, (D.φ p).symm '' Metric.closedBall (0 : Euc5) (Real.sqrt (D.ε p / 4))

lemma obsSet_subset_clObsSet
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) :
    obsSet D ⊆ clObsSet D :=
  Set.iUnion_mono fun _ => Set.image_mono Metric.ball_subset_closedBall

lemma sqrt_eps_div_four_lt_half_R
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) (p : CritInStrip5D F a b) :
    Real.sqrt (D.ε p / 4) < D.R p / 2 := by
  have hsq : Real.sqrt (D.ε p / 4) ^ 2 < (D.R p / 2) ^ 2 := by
    rw [Real.sq_sqrt (by linarith [D.ε_pos p])]
    have hR := D.ε_le_R p
    have hRp := D.R_pos p
    nlinarith
  nlinarith [Real.sqrt_nonneg (D.ε p / 4), D.R_pos p]

lemma isOpen_obsSet
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) :
    IsOpen (obsSet D) := by
  refine isOpen_iUnion fun p => ?_
  have hsub : Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4)) ⊆ (D.φ p).target :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [sqrt_eps_div_four_lt_half_R D p, D.R_pos p]))).trans
      (D.cbR_sub_tgt p)
  have hEq : (D.φ p).symm '' Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4)) =
      (D.φ p).source ∩ (D.φ p) ⁻¹' Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(D.φ p).map_target (hsub hy), by rw [Set.mem_preimage, (D.φ p).right_inv (hsub hy)]; exact hy⟩
    · rintro ⟨hx, hφx⟩
      exact ⟨D.φ p x, hφx, (D.φ p).left_inv hx⟩
  rw [hEq]
  exact (D.φ p).continuousOn.isOpen_inter_preimage (D.φ p).open_source Metric.isOpen_ball

lemma locallyFinite_BR
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k) {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) :
    LocallyFinite (fun p : CritInStrip5D F a b => (D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p)) := by
  intro x
  obtain ⟨N, hN⟩ := hslab_unbdd x
  refine ⟨{w : X | r_sm w < slabCut (2 * N + 2)},
    (isOpen_lt hr_cont continuous_const).mem_nhds hN, ?_⟩
  refine (D.slabOf_fin (2 * N + 2)).subset ?_
  intro p hp
  rcases hp with ⟨w, hwB, hwr⟩
  have hwslab := D.BR_sub_slab p hwB
  by_contra hgt
  have hgt' : 2 * N + 2 < D.slabOf p := Nat.lt_of_not_ge hgt
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : D.slabOf p ≠ 0) with ⟨m, hm⟩
  rw [hm] at hwslab
  have h1 : slabCut m < r_sm w := wallFreeSlabOn_gt_slabCut hδ_pos hwslab
  have h2 : slabCut (2 * N + 2) ≤ slabCut m := hslab_mono.monotone (by omega)
  have h3 : r_sm w < slabCut (2 * N + 2) := hwr
  linarith

lemma isClosed_clObsSet
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k) {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) :
    IsClosed (clObsSet D) := by
  have hlf : LocallyFinite (fun p : CritInStrip5D F a b =>
      (D.φ p).symm '' Metric.closedBall (0 : Euc5) (Real.sqrt (D.ε p / 4))) :=
    (locallyFinite_BR hr_cont hslab_mono hslab_unbdd hδ_pos D).subset fun p =>
      Set.image_mono (Metric.closedBall_subset_closedBall
        (by linarith [sqrt_eps_div_four_lt_half_R D p, D.R_pos p]))
  refine hlf.isClosed_iUnion fun p => ?_
  have hsub : Metric.closedBall (0 : Euc5) (Real.sqrt (D.ε p / 4)) ⊆ (D.φ p).target :=
    (Metric.closedBall_subset_closedBall
      (by linarith [sqrt_eps_div_four_lt_half_R D p, D.R_pos p])).trans (D.cbR_sub_tgt p)
  exact ((isCompact_closedBall (0 : Euc5) _).image_of_continuousOn
    ((D.φ p).continuousOn_symm.mono hsub)).isClosed

lemma crit_mem_obsSet
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    {x : X} (ha : a ≤ F x) (hb : F x ≤ b) (hc : IsCriticalPt 5 F x) :
    x ∈ obsSet D := by
  let p : CritInStrip5D F a b := ⟨x, ha, hb, hc⟩
  refine Set.mem_iUnion.mpr ⟨p, 0, Metric.mem_ball_self (Real.sqrt_pos.mpr (by linarith [D.ε_pos p])), ?_⟩
  rw [← D.φ_zero p, (D.φ p).left_inv (D.φ_src p)]

/-- Obstacle-avoiding flow for a bounded-spread adapted Morse strip.
Constructs a global normalized collinear flow `Φ_ext` from compactly supported smooth flows
`Φ_N` on `W \ obsSet D`, with trapping from uniform spread, local `C^∞` agreement, and the
exact Morse-ball trajectory calculus! -/
structure ObstacleAvoidingFlow5D
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) where
  X_N : ℕ → SmoothVectorField 5 X
  W_N : ℕ → Set X
  Φ_N : ℕ → ℝ → X → X
  WN_open : ∀ N, IsOpen (W_N N)
  XN_col : ∀ (N : ℕ) (w : X), w ∈ W_N N →
    (X_N N).toFun w = (D.X_glob.lieDeriv F w)⁻¹ • D.X_glob.toFun w
  ΦN_zero : ∀ N w, Φ_N N 0 w = w
  ΦN_add : ∀ N s t w, Φ_N N s (Φ_N N t w) = Φ_N N (s + t) w
  ΦN_sm : ∀ N, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (Φ_N N))
  ΦN_curve : ∀ N w, (X_N N).IsIntegralCurve (fun t => Φ_N N t w) Set.univ
  ΦN_spread : ∀ N s t x, |r_sm (Φ_N N t x) - r_sm (Φ_N N s x)| ≤ D.spreadBound
  trap_N : ∀ (N : ℕ) (z : X) (t : ℝ),
    r_sm z < slabCut (2 * N + 2) → a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
    (∀ τ ∈ Set.uIcc 0 t, Φ_N N τ z ∉ obsSet D) →
    ∀ τ ∈ Set.uIcc 0 t,
      r_sm (Φ_N N τ z) < slabCut (2 * N + 3) ∧ F (Φ_N N τ z) = F z + τ ∧ Φ_N N τ z ∈ W_N N
  trap_slab_reach : ∀ (N : ℕ) (p : CritInStrip5D F a b) (z : X) (t : ℝ),
    z ∈ wallFreeSlabOn r_sm slabCut δ_wall (D.slabOf p) →
    r_sm z < slabCut (2 * N + 2) → a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
    (∀ τ ∈ Set.uIcc 0 t, Φ_N N τ z ∉ obsSet D) →
    ∀ τ ∈ Set.uIcc 0 t, ∀ q : CritInStrip5D F a b,
      Φ_N N τ z ∈ wallFreeSlabOn r_sm slabCut δ_wall (D.slabOf q) →
      D.slabOf q ≤ D.slabOf p + 4 ∧ D.slabOf p ≤ D.slabOf q + 4
  agree_N : ∀ (N₁ N₂ : ℕ) (z : X) (t : ℝ),
    r_sm z < slabCut (2 * N₁ + 2) → r_sm z < slabCut (2 * N₂ + 2) →
    a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
    (∀ τ ∈ Set.uIcc 0 t, Φ_N N₁ τ z ∉ obsSet D) →
    ∀ τ ∈ Set.uIcc 0 t, Φ_N N₁ τ z = Φ_N N₂ τ z
  Φ_ext : ℝ → X → X
  Φ_ext_spread : ∀ t z, |r_sm (Φ_ext t z) - r_sm z| ≤ D.spreadBound
  Φ_ext_eq_N : ∀ (N : ℕ) (z : X) (t : ℝ),
    r_sm z < slabCut (2 * N + 2) → a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
    (∀ τ ∈ Set.uIcc 0 t, Φ_N N τ z ∉ obsSet D) →
    ∀ τ ∈ Set.uIcc 0 t, Φ_ext τ z = Φ_N N τ z


/-- The auxiliary exhaustion has gaps at least as wide as the trajectory spread bound.
The gaps reserve room for the flow cutoffs and put a finite bound on the nearby Morse balls. -/
theorem exists_boundedSpread_morse_obstacle_flow_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (_hr_sm : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ}
    (hK : ∀ B : ℝ, IsCompact {x : X | r_sm x ≤ B ∧ F x ∈ Icc a b})
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (hgap : ∀ k, slabCut k + D.spreadBound ≤ slabCut (k + 1)) :
    Nonempty (ObstacleAvoidingFlow5D D) := by
  classical
  obtain ⟨O⟩ := exists_boundedSpread_obstacle_avoiding_flow_5d hF_sm D.X_glob
    D.spreadBound_nonneg D.X_glob_spread hK (isOpen_obsSet D)
    (fun n => slabCut (2 * n + 4)) fun x hx hno =>
      (D.X_glob_pos_iff x hx.1 hx.2).mpr fun hc => hno (crit_mem_obsSet D hx.1 hx.2 hc)
  have hmargin (N : ℕ) (z : X) (hz : r_sm z < slabCut (2 * N + 2)) :
      r_sm z + D.spreadBound ≤ slabCut (2 * N + 4) :=
    ((add_le_add hz.le le_rfl).trans (hgap (2 * N + 2))).trans
      (hslab_mono.monotone (by omega : 2 * N + 2 + 1 ≤ 2 * N + 4))
  have hagree : ∀ (i j : ℕ) (z : X) (t : ℝ),
      r_sm z < slabCut (2 * i + 2) → r_sm z < slabCut (2 * j + 2) →
      a ≤ F z → F z ≤ b → a ≤ F z + t → F z + t ≤ b →
      (∀ τ ∈ uIcc 0 t, O.Φ i τ z ∉ obsSet D) →
      ∀ τ ∈ uIcc 0 t, O.Φ i τ z = O.Φ j τ z :=
    fun i j z t hi hj ha hb hta htb =>
      O.agree i j z t (hmargin i z hi) (hmargin j z hj) ⟨ha, hb⟩ ⟨hta, htb⟩
  let N_of : X → ℕ := fun z => (hslab_unbdd z).choose
  have hN_of_lt (z : X) : r_sm z < slabCut (2 * N_of z + 2) :=
    (hslab_unbdd z).choose_spec
  have hnear {p q : ℕ} {x y : X} (hx : x ∈ wallFreeSlabOn r_sm slabCut δ_wall p)
      (hy : y ∈ wallFreeSlabOn r_sm slabCut δ_wall q)
      (hd : r_sm y - r_sm x ≤ D.spreadBound) : q ≤ p + 4 := by
    by_contra! h
    cases q with
    | zero => omega
    | succ q =>
      have hx' := wallFreeSlabOn_lt_slabCut hδ_pos hx
      have hy' := wallFreeSlabOn_gt_slabCut hδ_pos hy
      have hc := hslab_mono.monotone (by omega : p + 1 ≤ q)
      linarith [hgap p]
  refine ⟨{
    X_N := O.Y
    W_N := O.W
    Φ_N := O.Φ
    WN_open := O.open_W
    XN_col := O.collinear
    ΦN_zero := O.zero
    ΦN_add := O.add
    ΦN_sm := O.smooth
    ΦN_curve := O.integralCurve
    ΦN_spread := O.spread
    trap_N := ?_
    trap_slab_reach := ?_
    agree_N := hagree
    Φ_ext := fun t z => O.Φ (N_of z) t z
    Φ_ext_spread := fun t z => by simpa only [O.zero] using O.spread (N_of z) 0 t z
    Φ_ext_eq_N := fun N z t hzr ha hb hta htb havoid τ hτ =>
      (hagree N (N_of z) z t hzr (hN_of_lt z) ha hb hta htb havoid τ hτ).symm }⟩
  · intro N z t hz ha hb hta htb havoid τ hτ
    have hd := (abs_le.mp (O.spread N 0 τ z)).2
    rw [O.zero] at hd
    exact ⟨by linarith [hgap (2 * N + 2)],
      O.segment N z t (hmargin N z hz) ⟨ha, hb⟩ ⟨hta, htb⟩ havoid τ hτ⟩
  · intro N p z _ hp _ _ _ _ _ _ τ _ q hq
    have hd := abs_le.mp (O.spread N 0 τ z)
    rw [O.zero] at hd
    exact ⟨hnear hp hq hd.2, hnear hq hp (by linarith [hd.1])⟩

lemma ObstacleAvoidingFlow5D.morse23_exact_on_segment
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D)
    {N : ℕ} {z : X} {p : CritInStrip5D F a b} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (hW : ∀ τ ∈ Set.Icc s₁ s₂, O.Φ_N N τ z ∈ O.W_N N)
    (hin : ∀ τ ∈ Set.Icc s₁ s₂,
      O.Φ_N N τ z ∈ (D.φ p).symm '' (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0})) :
    let y : ℝ → Euc5 := fun τ => D.φ p (O.Φ_N N τ z)
    let u : ℝ → Euc 2 := fun τ => ((prodEucIso 2 3).symm (y τ)).1
    let v_vec : ℝ → Euc 3 := fun τ => ((prodEucIso 2 3).symm (y τ)).2
    (∀ τ ∈ Set.Icc s₁ s₂, ‖u τ‖ ^ 2 * ‖v_vec τ‖ ^ 2 = ‖u s₁‖ ^ 2 * ‖v_vec s₁‖ ^ 2) ∧
    (∀ τ₁ ∈ Set.Icc s₁ s₂, ∀ τ₂ ∈ Set.Icc s₁ s₂, τ₁ ≤ τ₂ →
      ‖u τ₂‖ ^ 2 ≤ ‖u τ₁‖ ^ 2 ∧ ‖v_vec τ₁‖ ^ 2 ≤ ‖v_vec τ₂‖ ^ 2) ∧
    (v_vec s₁ ≠ 0 → ∀ τ ∈ Set.Icc s₁ s₂,
      0 < ‖v_vec τ‖ ^ 2 ∧
      u τ = (1 / Real.sqrt (‖v_vec τ‖ ^ 2 / ‖v_vec s₁‖ ^ 2)) • u s₁ ∧
      v_vec τ = Real.sqrt (‖v_vec τ‖ ^ 2 / ‖v_vec s₁‖ ^ 2) • v_vec s₁) := by
  intro y u v_vec
  have hmax : D.φ p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ X :=
    mem_maximalAtlas_of_contMDiffOn (D.φ p) (D.φ_sm p) (D.φ_symm_sm p)
  have hmem : ∀ τ ∈ Set.Icc s₁ s₂, y τ ∈ Metric.closedBall (0 : Euc5) (D.R p / 2) ∧ y τ ≠ 0 ∧
      O.Φ_N N τ z ∈ (D.φ p).source := fun τ hτ => by
    obtain ⟨w, ⟨hw_cb, hw_ne⟩, hw_eq⟩ := hin τ hτ
    have hw_tgt : w ∈ (D.φ p).target :=
      D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) hw_cb)
    have hyw : y τ = w := by dsimp only [y]; rw [← hw_eq, (D.φ p).right_inv hw_tgt]
    refine ⟨hyw ▸ hw_cb, hyw ▸ hw_ne, hw_eq ▸ (D.φ p).map_target hw_tgt⟩
  have hderiv : ∀ τ ∈ Set.Icc s₁ s₂,
      HasDerivAt y ((2 * ‖y τ‖ ^ 2)⁻¹ • morseGradVec 2 5 (y τ)) τ := fun τ hτ => by
    have h1 := (O.ΦN_curve N z).2 τ (Set.mem_univ τ) (D.φ p) hmax (hmem τ hτ).2.2
    have hsymm : (D.φ p).symm (y τ) = O.Φ_N N τ z := (D.φ p).left_inv (hmem τ hτ).2.2
    have hch : chartVec (D.φ p) (O.X_N N).toFun (y τ) =
        (2 * ‖y τ‖ ^ 2)⁻¹ • morseGradVec 2 5 (y τ) := by
      unfold chartVec
      rw [hsymm, O.XN_col N _ (hW τ hτ), map_smul, ← hsymm, D.lieDeriv_eq_two_norm_sq hF_sm p (hmem τ hτ).1]
      change (2 * ‖y τ‖ ^ 2)⁻¹ • chartVec (D.φ p) D.X_glob.toFun (y τ) = _
      rw [D.X_glob_morse p (y τ) (hmem τ hτ).1]
    rwa [hch] at h1
  exact normalized_morse23_ode_exact hs (fun τ hτ => (hmem τ hτ).2.1) hderiv

end ObstacleAvoidingFlow5D


/-- Auxiliary exhaustion cuts, with buffers disjoint from the critical radii.
The gap between successive cuts can be chosen larger than any given spread bound. -/
theorem exists_buffered_radius_cuts {X : Type*} (r : X → ℝ) (C : Set X)
    (hfin : ∀ B : ℝ, {x ∈ C | r x ≤ B}.Finite) {L : ℝ} (hL : 0 ≤ L) :
    ∃ (cut buffer : ℕ → ℝ), StrictMono cut ∧
      (∀ x, ∃ N : ℕ, r x < cut (2 * N + 2)) ∧
      (∀ k, 0 < buffer k) ∧ (∀ k, cut k + L ≤ cut (k + 1)) ∧
      ∀ x ∈ C, ∀ k, buffer k < |r x - cut k| := by
  classical
  let step := L + 2
  have hstep : 1 ≤ step := by dsimp [step]; linarith
  have each (k : ℕ) : ∃ t d : ℝ, step * k < t ∧ t < step * k + 1 ∧
      0 < d ∧ ∀ x ∈ C, d < |r x - t| := by
    let bad := r '' {x ∈ C | r x ≤ step * k + 2}
    have hbad : bad.Finite := (hfin _).image r
    have hInf : (Ioo (step * k) (step * k + 1)).Infinite := Set.Ioo_infinite (by linarith)
    obtain ⟨t, ht, htbad⟩ := Set.Infinite.exists_notMem_finite hInf hbad
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hbad.isClosed.isOpen_compl t htbad
    refine ⟨t, min (d / 2) (1 / 2), ht.1, ht.2, lt_min (half_pos hd) (by norm_num), ?_⟩
    intro x hx
    by_cases hr : r x ≤ step * k + 2
    · have hnot : r x ∉ Metric.ball t d := fun hm => hball hm ⟨x, ⟨hx, hr⟩, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq] at hnot
      exact (min_le_left _ _).trans_lt ((half_lt_self hd).trans_le (le_of_not_gt hnot))
    · rw [abs_of_pos (by linarith [ht.2] : 0 < r x - t)]
      have ht' := ht.2
      exact (min_le_right _ _).trans_lt (by linarith [lt_of_not_ge hr])
  choose cut buffer hlo hhi hbuf hfree using each
  have hgap (k : ℕ) : cut k + L < cut (k + 1) := by
    have hl := hlo (k + 1)
    have hh := hhi k
    push_cast at hl
    dsimp only [step] at hl hh
    linarith
  refine ⟨cut, buffer, strictMono_nat_of_lt_succ (fun k => by linarith [hgap k]),
    ?_, hbuf, fun k => (hgap k).le, fun x hx k => hfree k x hx⟩
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt (r x)
  refine ⟨N, hN.trans (lt_of_le_of_lt ?_ (hlo (2 * N + 2)))⟩
  push_cast
  have hN₀ : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith [mul_nonneg (sub_nonneg.mpr hstep) (show 0 ≤ 2 * (N : ℝ) + 2 by positivity)]

section RawHandleAndAvoidance5D

/-- Raw standard 2-handle body inside Morse chart `D.φ p`:
`(D.φ p).symm '' (prodEucIso 2 3 '' StdHandle23 (D.ε p))`. -/
private def rawHandle2
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) : Set X :=
  (D.φ p).symm '' (prodEucIso 2 3 '' StdHandle23 (D.ε p))

/-- Point on the bottom face `∂_- rawHandle2 D p` (at constant height `v - D.ε p`) indexed by `ModelA2`. -/
private def rawAttachPt
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) (q : ModelA2) : X :=
  (D.φ p).symm (prodEucIso 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).1)

/-- Point on the extended radius-2 belt slice `{‖v‖² = D.ε p, ‖u‖² ≤ 8 * D.ε p}` inside `D.φ p`. -/
private def rawTubePt
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b)
    (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3) : X :=
  (D.φ p).symm (prodEucIso 2 3 (Real.sqrt (2 * D.ε p) • w.1, Real.sqrt (D.ε p) • θ.1))

private lemma stdHandle23_norm_sq_le
    {ε : ℝ} (_hε : 0 < ε) {q : Euc 2 × Euc 3} (hq : q ∈ StdHandle23 ε) :
    ‖prodEucIso 2 3 q‖ ^ 2 ≤ 3 * ε := by
  rw [prodEucIso_norm_sq]
  have h1 : -ε ≤ -‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := hq.1
  have h2 : ‖q.2‖ ^ 2 ≤ ε := hq.2
  linarith

private lemma rawHandle2_sub_halfBall
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) (p : CritInStrip5D F a b) :
    rawHandle2 D p ⊆ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  refine ⟨prodEucIso 2 3 q, ?_, rfl⟩
  rw [Metric.mem_ball, dist_zero_right]
  have h1 := stdHandle23_norm_sq_le (D.ε_pos p) hq
  have h2 := D.ε_le_R p
  have hRp := D.R_pos p
  nlinarith [norm_nonneg (prodEucIso 2 3 q)]

private lemma rawHandle2_F_bounds
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) {x : X} (hx : x ∈ rawHandle2 D p) :
    v - D.ε p ≤ F x ∧ F x ≤ v + D.ε p := by
  rcases hx with ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  have hmem : prodEucIso 2 3 q ∈ (D.φ p).target := by
    have h1 := stdHandle23_norm_sq_le (D.ε_pos p) hq
    have h2 := D.ε_le_R p; have hRp := D.R_pos p
    exact D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]; nlinarith [norm_nonneg (prodEucIso 2 3 q)]))
  rw [D.φ_quad p _ hmem, morseQuad_prodEucIso_23]
  have hlo : -D.ε p ≤ -‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := hq.1
  have hhi : ‖q.2‖ ^ 2 ≤ D.ε p := hq.2
  unfold morseModel
  constructor <;> linarith [sq_nonneg ‖q.1‖]

private lemma rawTubePt_coord_norm_sq
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b)
    (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3) :
    ‖Real.sqrt (2 * D.ε p) • w.1‖ ^ 2 = 2 * D.ε p * ‖w.1‖ ^ 2 ∧
    ‖Real.sqrt (D.ε p) • θ.1‖ ^ 2 = D.ε p ∧
    ‖prodEucIso 2 3 (Real.sqrt (2 * D.ε p) • w.1, Real.sqrt (D.ε p) • θ.1)‖ ^ 2 ≤ 9 * D.ε p := by
  have hε := D.ε_pos p
  have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
  have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hn1 : ‖Real.sqrt (2 * D.ε p) • w.1‖ ^ 2 = 2 * D.ε p * ‖w.1‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)]
  have hn2 : ‖Real.sqrt (D.ε p) • θ.1‖ ^ 2 = D.ε p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hε.le, hθ]; ring
  refine ⟨hn1, hn2, ?_⟩
  rw [prodEucIso_norm_sq, hn1, hn2]
  have hwsq : ‖w.1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg w.1]
  nlinarith

private lemma rawTubePt_mem_halfBall
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b)
    (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3) :
    prodEucIso 2 3 (Real.sqrt (2 * D.ε p) • w.1, Real.sqrt (D.ε p) • θ.1) ∈
      Metric.ball (0 : Euc5) (D.R p / 2) := by
  rw [Metric.mem_ball, dist_zero_right]
  have h9 := (rawTubePt_coord_norm_sq D p w θ).2.2
  have hεR := D.ε_le_R p; have hRp := D.R_pos p
  nlinarith [norm_nonneg (prodEucIso 2 3 (Real.sqrt (2 * D.ε p) • w.1, Real.sqrt (D.ε p) • θ.1))]

private lemma F_rawTubePt
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b)
    (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3) :
    F (rawTubePt D p w θ) = v + D.ε p * (1 - 2 * ‖w.1‖ ^ 2) := by
  have hmem : prodEucIso 2 3 (Real.sqrt (2 * D.ε p) • w.1, Real.sqrt (D.ε p) • θ.1) ∈ (D.φ p).target :=
    D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
      (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w θ)))
  unfold rawTubePt
  rw [D.φ_quad p _ hmem, morseQuad_prodEucIso_23]
  unfold morseModel
  rw [(rawTubePt_coord_norm_sq D p w θ).1, (rawTubePt_coord_norm_sq D p w θ).2.1]
  ring

private lemma rawTubePt_u_sq_le_16
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b)
    (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3) :
    ‖Real.sqrt (2 * D.ε p) • w.1‖ ^ 2 ≤ 16 * D.ε p := by
  rw [(rawTubePt_coord_norm_sq D p w θ).1]
  have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
  have hwsq : ‖w.1‖ ^ 2 ≤ 4 := by nlinarith only [hw, norm_nonneg w.1]
  nlinarith only [hwsq, D.ε_pos p]

private lemma F_rawTubePt_mem_Icc
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b)
    (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3) :
    a ≤ F (rawTubePt D p w θ) ∧ F (rawTubePt D p w θ) ≤ b := by
  rw [F_rawTubePt D p w θ]
  have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
  have hwsq : ‖w.1‖ ^ 2 ≤ 4 := by nlinarith only [hw, norm_nonneg w.1]
  have h1 : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
  have h2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
  constructor
  · nlinarith only [hwsq, h1, D.ε_pos p]
  · nlinarith only [sq_nonneg ‖w.1‖, h2, D.ε_pos p]

private lemma F_rawAttachPt
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) (q : ModelA2) :
    F (rawAttachPt D p q) = v - D.ε p := by
  let pt := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩
  have hmod : morseModel 2 3 pt.1 = -D.ε p := by
    have h := (stdHandle23HomeoModelH2Cap_attach (D.ε_pos p) pt).mp
    rw [(stdHandle23HomeoModelH2Cap (D.ε_pos p)).apply_symm_apply] at h
    exact h q.2
  have hnsq : ‖prodEucIso 2 3 pt.1‖ ^ 2 ≤ 3 * D.ε p := stdHandle23_norm_sq_le (D.ε_pos p) pt.2
  have hlt : ‖prodEucIso 2 3 pt.1‖ < D.R p / 2 := by
    have hεR := D.ε_le_R p; have hRp := D.R_pos p
    nlinarith [norm_nonneg (prodEucIso 2 3 pt.1)]
  have hmem : prodEucIso 2 3 pt.1 ∈ (D.φ p).target :=
    D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith [D.R_pos p]))
  change F ((D.φ p).symm (prodEucIso 2 3 pt.1)) = v - D.ε p
  rw [D.φ_quad p _ hmem, morseQuad_prodEucIso_23, hmod]; ring

/-- Open annulus `(D.φ p).symm '' (ball 0 (R p / 2) \ closedBall 0 (√(ε p / 4)))` inside `B_p`. -/
private def openMorseAnnulus
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) : Set X :=
  (D.φ p).symm '' (Metric.ball (0 : Euc5) (D.R p / 2) \ Metric.closedBall (0 : Euc5) (Real.sqrt (D.ε p / 4)))

private lemma isOpen_openMorseAnnulus
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) (p : CritInStrip5D F a b) :
    IsOpen (openMorseAnnulus D p) := by
  let A : Set Euc5 := Metric.ball (0 : Euc5) (D.R p / 2) \ Metric.closedBall (0 : Euc5) (Real.sqrt (D.ε p / 4))
  have hA_open : IsOpen A := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hA_sub : A ⊆ (D.φ p).target := fun y hy =>
    D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hy.1))
  have hEq : openMorseAnnulus D p = (D.φ p).source ∩ (D.φ p) ⁻¹' A := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(D.φ p).map_target (hA_sub hy), by rw [Set.mem_preimage, (D.φ p).right_inv (hA_sub hy)]; exact hy⟩
    · rintro ⟨hx, hφx⟩
      exact ⟨D.φ p x, hφx, (D.φ p).left_inv hx⟩
  rw [hEq]
  exact (D.φ p).continuousOn.isOpen_inter_preimage (D.φ p).open_source hA_open

private lemma mem_clObsSet_of_mem_BR_iff
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) {y : Euc5} (hy : y ∈ Metric.closedBall (0 : Euc5) (D.R p)) :
    (D.φ p).symm y ∈ clObsSet D ↔ y ∈ Metric.closedBall (0 : Euc5) (Real.sqrt (D.ε p / 4)) := by
  constructor
  · intro h
    rcases Set.mem_iUnion.mp h with ⟨q, z, hz, hzEq⟩
    have hq_eq : q = p := by
      by_contra hne
      have hzR : z ∈ Metric.closedBall (0 : Euc5) (D.R q) :=
        Metric.closedBall_subset_closedBall (by linarith [sqrt_eps_div_four_lt_half_R D q, D.R_pos q]) hz
      exact Set.disjoint_left.mp (D.BR_disj hne) ⟨z, hzR, rfl⟩ ⟨y, hy, hzEq.symm⟩
    subst hq_eq
    have hz_tgt : z ∈ (D.φ q).target :=
      D.cbR_sub_tgt q (Metric.closedBall_subset_closedBall
        (by linarith [sqrt_eps_div_four_lt_half_R D q, D.R_pos q]) hz)
    have hzy : z = y := by
      have h1 := congrArg (D.φ q) hzEq
      rw [(D.φ q).right_inv hz_tgt, (D.φ q).right_inv (D.cbR_sub_tgt q hy)] at h1
      exact h1
    rwa [← hzy]
  · intro h
    exact Set.mem_iUnion.mpr ⟨p, y, h, rfl⟩

private lemma mem_obsSet_of_mem_BR_iff
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) {y : Euc5} (hy : y ∈ Metric.closedBall (0 : Euc5) (D.R p)) :
    (D.φ p).symm y ∈ obsSet D ↔ y ∈ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4)) := by
  constructor
  · intro h
    rcases Set.mem_iUnion.mp h with ⟨q, z, hz, hzEq⟩
    have hq_eq : q = p := by
      by_contra hne
      have hzR : z ∈ Metric.closedBall (0 : Euc5) (D.R q) :=
        Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by linarith [sqrt_eps_div_four_lt_half_R D q, D.R_pos q])) hz
      exact Set.disjoint_left.mp (D.BR_disj hne) ⟨z, hzR, rfl⟩ ⟨y, hy, hzEq.symm⟩
    subst hq_eq
    have hz_tgt : z ∈ (D.φ q).target :=
      D.cbR_sub_tgt q (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [sqrt_eps_div_four_lt_half_R D q, D.R_pos q])) hz)
    have hzy : z = y := by
      have h1 := congrArg (D.φ q) hzEq
      rw [(D.φ q).right_inv hz_tgt, (D.φ q).right_inv (D.cbR_sub_tgt q hy)] at h1
      exact h1
    rwa [← hzy]
  · intro h
    exact Set.mem_iUnion.mpr ⟨p, y, h, rfl⟩

private lemma halfBall_closure_of_openAnnulus_limit
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) {γ : ℝ → X} (hγ_cont : Continuous γ)
    {s₁ s₂ : ℝ} (hs : s₁ < s₂)
    (hin : ∀ τ ∈ Set.Ico s₁ s₂, γ τ ∈ openMorseAnnulus D p) :
    γ s₂ ∈ (D.φ p).symm ''
      (Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4))) := by
  let K : Set X := (D.φ p).symm ''
    (Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4)))
  have hK_cpt : IsCompact K := by
    have hsub : Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4)) ⊆
        (D.φ p).target := fun y hy =>
      D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) hy.1)
    exact ((isCompact_closedBall (0 : Euc5) _).diff Metric.isOpen_ball).image_of_continuousOn
      ((D.φ p).continuousOn_symm.mono hsub)
  have hK_cl : IsClosed K := hK_cpt.isClosed
  have hpre_cl : IsClosed (γ ⁻¹' K) := hK_cl.preimage hγ_cont
  have hsub : Set.Ico s₁ s₂ ⊆ γ ⁻¹' K := fun τ hτ => by
    rcases hin τ hτ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
    exact ⟨y, ⟨Metric.ball_subset_closedBall hy1, fun h => hy2 (Metric.ball_subset_closedBall h)⟩, hyEq⟩
  have hs₂_cl : s₂ ∈ closure (Set.Ico s₁ s₂) := by
    rw [closure_Ico hs.ne]; exact ⟨hs.le, le_rfl⟩
  exact (closure_minimal hsub hpre_cl) hs₂_cl

private lemma halfBall_closure_of_openAnnulus_limit_left
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) {γ : ℝ → X} (hγ_cont : Continuous γ)
    {s₁ s₂ : ℝ} (hs : s₁ < s₂)
    (hin : ∀ τ ∈ Set.Ioc s₁ s₂, γ τ ∈ openMorseAnnulus D p) :
    γ s₁ ∈ (D.φ p).symm ''
      (Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4))) := by
  let K : Set X := (D.φ p).symm ''
    (Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4)))
  have hK_cl : IsClosed K := by
    have hsub : Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4)) ⊆
        (D.φ p).target := fun y hy =>
      D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) hy.1)
    exact (((isCompact_closedBall (0 : Euc5) _).diff Metric.isOpen_ball).image_of_continuousOn
      ((D.φ p).continuousOn_symm.mono hsub)).isClosed
  have hsub : Set.Ioc s₁ s₂ ⊆ γ ⁻¹' K := fun τ hτ => by
    rcases hin τ hτ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
    exact ⟨y, ⟨Metric.ball_subset_closedBall hy1, fun h => hy2 (Metric.ball_subset_closedBall h)⟩, hyEq⟩
  have hs₁_cl : s₁ ∈ closure (Set.Ioc s₁ s₂) := by
    rw [closure_Ioc hs.ne]; exact ⟨le_rfl, hs.le⟩
  exact (closure_minimal hsub (hK_cl.preimage hγ_cont)) hs₁_cl

set_option maxHeartbeats 1200000 in
/-- **Master Upward Lemma (`up_from_tube_coords_exact`)**:
Starting from ANY `(u₀, v₀) : Euc 2 × Euc 3` with `‖u₀‖² ≤ 16 * D.ε p` and `‖v₀‖² = D.ε p`
inside `D.φ p`:
1. On `[0, t_hi]` (`t_hi = (v + 10 * D.ε p) - F z₀`), the trajectory stays strictly inside
   `openMorseAnnulus D p` (hence avoids `clObsSet D`),
2. At `t_hi`, it lands **IDENTICALLY** at `morse23FlowToConstLevel (D.ε p) (10 * D.ε p) u₀ v₀`,
3. On the entire upward interval `[0, b - F z₀]`, it avoids `clObsSet D` AND never hits any
   `rawHandle2 D q` or `{‖u‖² ≤ 16 * D.ε q, ‖v‖² = D.ε q}` for any `q ≠ p`! -/
private theorem up_from_tube_coords_exact
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (_hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D)
    (p : CritInStrip5D F a b)
    {u₀ : Euc 2} {v₀ : Euc 3} (hu₀ : ‖u₀‖ ^ 2 ≤ 16 * D.ε p) (hv₀ : ‖v₀‖ ^ 2 = D.ε p)
    {N : ℕ} (hzr : r_sm ((D.φ p).symm (prodEucIso 2 3 (u₀, v₀))) < slabCut (2 * N + 2)) :
    let z₀ : X := (D.φ p).symm (prodEucIso 2 3 (u₀, v₀))
    let t_hi : ℝ := (v + 10 * D.ε p) - F z₀
    let t_top : ℝ := b - F z₀
    0 ≤ t_hi ∧ t_hi ≤ t_top ∧
    (∀ τ ∈ Set.Icc 0 t_hi, O.Φ_N N τ z₀ ∈ openMorseAnnulus D p) ∧
    O.Φ_N N t_hi z₀ = (D.φ p).symm (prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p) u₀ v₀)) ∧
    (∀ τ ∈ Set.Icc 0 t_top, O.Φ_N N τ z₀ ∉ clObsSet D) ∧
    (∀ τ ∈ Set.Icc 0 t_top, ∀ q : CritInStrip5D F a b, q ≠ p →
      ∀ (uq : Euc 2) (vq : Euc 3), ‖uq‖ ^ 2 ≤ 16 * D.ε q → ‖vq‖ ^ 2 ≤ D.ε q →
        O.Φ_N N τ z₀ ≠ (D.φ q).symm (prodEucIso 2 3 (uq, vq))) := by
  intro z₀ t_hi t_top
  have hε := D.ε_pos p
  have hεR := D.ε_le_R p
  have hεgap := D.ε_le_gap p
  have hRp := D.R_pos p
  have hy0_sq : ‖prodEucIso 2 3 (u₀, v₀)‖ ^ 2 ≤ 17 * D.ε p := by
    rw [prodEucIso_norm_sq, hv₀]; linarith
  have hy0_ball : prodEucIso 2 3 (u₀, v₀) ∈ Metric.ball (0 : Euc5) (D.R p / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg (prodEucIso 2 3 (u₀, v₀))]
  have hy0_cbR : prodEucIso 2 3 (u₀, v₀) ∈ Metric.closedBall (0 : Euc5) (D.R p) :=
    Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy0_ball)
  have hy0_tgt : prodEucIso 2 3 (u₀, v₀) ∈ (D.φ p).target := D.cbR_sub_tgt p hy0_cbR
  have hy0_not_clObs : prodEucIso 2 3 (u₀, v₀) ∉ Metric.closedBall (0 : Euc5) (Real.sqrt (D.ε p / 4)) := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le]
    have hsq : Real.sqrt (D.ε p / 4) ^ 2 < ‖prodEucIso 2 3 (u₀, v₀)‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity), prodEucIso_norm_sq, hv₀]; linarith [sq_nonneg ‖u₀‖]
    nlinarith [Real.sqrt_nonneg (D.ε p / 4), norm_nonneg (prodEucIso 2 3 (u₀, v₀))]
  have hz0_ann : z₀ ∈ openMorseAnnulus D p := ⟨prodEucIso 2 3 (u₀, v₀), ⟨hy0_ball, hy0_not_clObs⟩, rfl⟩
  have hFz0 : F z₀ = v - ‖u₀‖ ^ 2 + D.ε p := by
    change F ((D.φ p).symm (prodEucIso 2 3 (u₀, v₀))) = _
    rw [D.φ_quad p _ hy0_tgt, morseQuad_prodEucIso_23]; unfold morseModel; rw [hv₀]; ring
  have hFz0_ge : a ≤ F z₀ := by
    have : D.ε p ≤ (v - a) / 4000 := hεgap.trans (by linarith [min_le_left (v - a) (b - v)])
    linarith
  have hFz0_le : F z₀ ≤ b := by
    have : D.ε p ≤ (b - v) / 4000 := hεgap.trans (by linarith [min_le_right (v - a) (b - v)])
    linarith [sq_nonneg ‖u₀‖]
  have ht_hi_nn : 0 ≤ t_hi := by dsimp only [t_hi]; rw [hFz0]; linarith [sq_nonneg ‖u₀‖]
  have ht_hi_le : t_hi ≤ t_top := by
    have : D.ε p ≤ (b - v) / 4000 := hεgap.trans (by linarith [min_le_right (v - a) (b - v)])
    dsimp only [t_hi, t_top]; linarith
  have hγ_cont : Continuous (fun τ => O.Φ_N N τ z₀) :=
    (O.ΦN_sm N).continuous.comp (continuous_id.prodMk continuous_const)
  -- Step 1: Stay strictly inside `openMorseAnnulus D p` on `[0, t_hi]`!
  have hstay_hi : ∀ τ ∈ Set.Icc 0 t_hi, O.Φ_N N τ z₀ ∈ openMorseAnnulus D p := by
    by_contra hnot
    push Not at hnot
    let Bad : Set ℝ := {τ ∈ Set.Icc 0 t_hi | O.Φ_N N τ z₀ ∉ openMorseAnnulus D p}
    have hBad_ne : Bad.Nonempty := by rcases hnot with ⟨τ, hτ, hno⟩; exact ⟨τ, hτ, hno⟩
    have hBad_cl : IsClosed Bad := isClosed_Icc.inter ((isOpen_openMorseAnnulus D p).isClosed_compl.preimage hγ_cont)
    let τ₁ : ℝ := sInf Bad
    have hτ₁_mem : τ₁ ∈ Bad := hBad_cl.csInf_mem hBad_ne ⟨0, fun _ h => h.1.1⟩
    have hτ₁_pos : 0 < τ₁ := lt_of_le_of_ne hτ₁_mem.1.1 fun h0 => by
      have h0' := hτ₁_mem.2; rw [← h0, O.ΦN_zero N] at h0'; exact h0' hz0_ann
    have hin_Ico : ∀ τ ∈ Set.Ico 0 τ₁, O.Φ_N N τ z₀ ∈ openMorseAnnulus D p := fun τ hτ => by
      by_contra hno
      exact not_lt.mpr (csInf_le (s := Bad) ⟨0, fun _ h => h.1.1⟩ ⟨⟨hτ.1, hτ.2.le.trans hτ₁_mem.1.2⟩, hno⟩) hτ.2
    have hlim : O.Φ_N N τ₁ z₀ ∈ (D.φ p).symm ''
        (Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4))) :=
      halfBall_closure_of_openAnnulus_limit D p hγ_cont hτ₁_pos hin_Ico
    have hin_cb : ∀ τ ∈ Set.Icc 0 τ₁, O.Φ_N N τ z₀ ∈ (D.φ p).symm ''
        (Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4))) := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · exact hlim
      · rcases hin_Ico τ ⟨hτ.1, hlt⟩ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
        exact ⟨y, ⟨Metric.ball_subset_closedBall hy1, fun h => hy2 (Metric.ball_subset_closedBall h)⟩, hyEq⟩
    have havoid : ∀ τ ∈ Set.uIcc 0 τ₁, O.Φ_N N τ z₀ ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_le hτ₁_pos.le] at hτ
      rcases hin_cb τ hτ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
      rw [← hyEq, mem_obsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) hy1)]
      exact hy2
    have htr := O.trap_N N z₀ τ₁ hzr hFz0_ge hFz0_le (by linarith) (by linarith [hτ₁_mem.1.2, ht_hi_le]) havoid
    have hin_ne0 : ∀ τ ∈ Set.Icc 0 τ₁, O.Φ_N N τ z₀ ∈ (D.φ p).symm ''
        (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := fun τ hτ => by
      rcases hin_cb τ hτ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
      refine ⟨y, ⟨hy1, fun h0 => hy2 ?_⟩, hyEq⟩
      rw [h0]; exact Metric.mem_ball_self (Real.sqrt_pos.mpr (by positivity))
    have hexact := O.morse23_exact_on_segment hF_sm hτ₁_pos.le
      (fun τ hτ => (htr τ (by rwa [Set.uIcc_of_le hτ₁_pos.le])).2.2) hin_ne0
    dsimp only at hexact
    let y₁ : Euc5 := D.φ p (O.Φ_N N τ₁ z₀)
    let u₁ : Euc 2 := ((prodEucIso 2 3).symm y₁).1
    let v₁ : Euc 3 := ((prodEucIso 2 3).symm y₁).2
    have hy0_eq : D.φ p (O.Φ_N N 0 z₀) = prodEucIso 2 3 (u₀, v₀) := by
      rw [O.ΦN_zero N]; exact (D.φ p).right_inv hy0_tgt
    have hu0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).1 = u₀ := by
      rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
    have hv0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).2 = v₀ := by
      rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
    have hmono := hexact.2.1 0 ⟨le_rfl, hτ₁_pos.le⟩ τ₁ ⟨hτ₁_pos.le, le_rfl⟩ hτ₁_pos.le
    rw [hu0_eq, hv0_eq] at hmono
    have hF1 : F (O.Φ_N N τ₁ z₀) = F z₀ + τ₁ := (htr τ₁ (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτ₁_pos.le, le_rfl⟩)).2.1
    rcases hlim with ⟨y₁', ⟨hy₁'_cb, hy₁'_out⟩, hy₁'_eq⟩
    have hy₁'_tgt : y₁' ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hy₁'_cb)
    have hy₁_eq : y₁ = y₁' := by dsimp only [y₁]; rw [← hy₁'_eq, (D.φ p).right_inv hy₁'_tgt]
    have hmod1 : -‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 ≤ 10 * D.ε p := by
      have hq := D.φ_quad p y₁' hy₁'_tgt
      rw [hy₁'_eq, hF1, ← hy₁_eq] at hq
      have hiso : prodEucIso 2 3 (u₁, v₁) = y₁ := (prodEucIso 2 3).apply_symm_apply y₁
      rw [← hiso, morseQuad_prodEucIso_23] at hq
      unfold morseModel at hq
      linarith [hτ₁_mem.1.2]
    have hny1_sq : ‖y₁‖ ^ 2 = ‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 := by
      have hiso : prodEucIso 2 3 (u₁, v₁) = y₁ := (prodEucIso 2 3).apply_symm_apply y₁
      rw [← hiso, prodEucIso_norm_sq]
    have hny1_lt : ‖y₁'‖ < D.R p / 2 := by
      rw [← hy₁_eq]
      have hsq : ‖y₁‖ ^ 2 < (D.R p / 2) ^ 2 := by nlinarith
      nlinarith [norm_nonneg y₁]
    have hny1_gt : Real.sqrt (D.ε p / 4) < ‖y₁'‖ := by
      rw [← hy₁_eq]
      have hsq : Real.sqrt (D.ε p / 4) ^ 2 < ‖y₁‖ ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg ‖u₁‖]
      nlinarith [Real.sqrt_nonneg (D.ε p / 4), norm_nonneg y₁]
    exact hτ₁_mem.2 ⟨y₁', ⟨Metric.mem_ball.mpr (by rwa [dist_zero_right]),
      fun h => not_lt.mpr (by simpa [Metric.mem_closedBall, dist_zero_right] using h) hny1_gt⟩, hy₁'_eq⟩
  -- Step 2: Exact landing at `t_hi` via `O.morse23_exact_on_segment` + `morse23_ratio_eq_flowFactor`!
  have havoid_hi : ∀ τ ∈ Set.uIcc 0 t_hi, O.Φ_N N τ z₀ ∉ obsSet D := fun τ hτ => by
    rw [Set.uIcc_of_le ht_hi_nn] at hτ
    rcases hstay_hi τ hτ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
    rw [← hyEq, mem_obsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy1))]
    exact fun h => hy2 (Metric.ball_subset_closedBall h)
  have htr_hi := O.trap_N N z₀ t_hi hzr hFz0_ge hFz0_le (by linarith) (by linarith [ht_hi_le]) havoid_hi
  have hland_hi : O.Φ_N N t_hi z₀ =
      (D.φ p).symm (prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p) u₀ v₀)) := by
    have hin_ne0 : ∀ τ ∈ Set.Icc 0 t_hi, O.Φ_N N τ z₀ ∈ (D.φ p).symm ''
        (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := fun τ hτ => by
      rcases hstay_hi τ hτ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
      exact ⟨y, ⟨Metric.ball_subset_closedBall hy1, fun h0 => hy2 (by rw [h0]; exact Metric.mem_closedBall_self (Real.sqrt_nonneg _))⟩, hyEq⟩
    have hexact := O.morse23_exact_on_segment hF_sm ht_hi_nn
      (fun τ hτ => (htr_hi τ (by rwa [Set.uIcc_of_le ht_hi_nn])).2.2) hin_ne0
    dsimp only at hexact
    have hy0_eq : D.φ p (O.Φ_N N 0 z₀) = prodEucIso 2 3 (u₀, v₀) := by
      rw [O.ΦN_zero N]; exact (D.φ p).right_inv hy0_tgt
    have hu0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).1 = u₀ := by
      rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
    have hv0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).2 = v₀ := by
      rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
    have hv0_ne : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).2 ≠ 0 := by
      rw [hv0_eq]; intro h0; rw [h0, norm_zero] at hv₀; linarith
    have hray := hexact.2.2 hv0_ne t_hi ⟨ht_hi_nn, le_rfl⟩
    have hprod := hexact.1 t_hi ⟨ht_hi_nn, le_rfl⟩
    rw [hu0_eq, hv0_eq] at hray hprod
    rcases hstay_hi t_hi ⟨ht_hi_nn, le_rfl⟩ with ⟨y_hi, ⟨hy_hi_b, _⟩, hy_hi_eq⟩
    have hy_hi_tgt : y_hi ∈ (D.φ p).target :=
      D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy_hi_b))
    have hφ_hi : D.φ p (O.Φ_N N t_hi z₀) = y_hi := by rw [← hy_hi_eq, (D.φ p).right_inv hy_hi_tgt]
    let u_hi : Euc 2 := ((prodEucIso 2 3).symm y_hi).1
    let v_hi : Euc 3 := ((prodEucIso 2 3).symm y_hi).2
    have hF_hi : F (O.Φ_N N t_hi z₀) = v + 10 * D.ε p := by
      have h1 := (htr_hi t_hi (by rw [Set.uIcc_of_le ht_hi_nn]; exact ⟨ht_hi_nn, le_rfl⟩)).2.1
      dsimp only [t_hi] at h1; linarith
    have hmod_hi : -‖u_hi‖ ^ 2 + ‖v_hi‖ ^ 2 = 10 * D.ε p := by
      have hq := D.φ_quad p y_hi hy_hi_tgt
      rw [hy_hi_eq, hF_hi] at hq
      have hiso : prodEucIso 2 3 (u_hi, v_hi) = y_hi := (prodEucIso 2 3).apply_symm_apply y_hi
      rw [← hiso, morseQuad_prodEucIso_23] at hq
      unfold morseModel at hq; linarith
    rw [hφ_hi] at hray hprod
    have hrat := morse23_ratio_eq_flowFactor hε (by positivity : (0 : ℝ) < 10 * D.ε p)
      hv₀ hprod hmod_hi hray.1
    rw [hrat] at hray
    have hpair_eq : (u_hi, v_hi) = morse23FlowToConstLevel (D.ε p) (10 * D.ε p) u₀ v₀ :=
      Prod.ext hray.2.1 hray.2.2
    have hy_eq_iso : y_hi = prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p) u₀ v₀) := by
      rw [← hpair_eq]; exact ((prodEucIso 2 3).apply_symm_apply y_hi).symm
    rw [← hy_hi_eq, hy_eq_iso]
  -- Step 3: Prove `∀ τ ∈ [0, t_top]`, `O.Φ_N N τ z₀ ∉ clObsSet D` AND never hits bad sets in `q ≠ p`!
  -- First establish a single helper: if `τ₂ ∈ [0, t_top]` satisfies `∀ s ∈ [0, τ₂), O.Φ_N N s z₀ ∉ obsSet D`
  -- AND `O.Φ_N N τ₂ z₀ ∈ (D.φ q).symm '' closedBall 0 (D.R q)` for some `q ≠ p`,
  -- then `v + (D.R p / 2)² - 32 * D.ε p ≤ F (O.Φ_N N τ₂ z₀)`!
  have hcross_other_height : ∀ (τ₂ : ℝ), τ₂ ∈ Set.Icc 0 t_top →
      (∀ s ∈ Set.uIcc 0 τ₂, O.Φ_N N s z₀ ∉ obsSet D) →
      ∀ q : CritInStrip5D F a b, q ≠ p →
      O.Φ_N N τ₂ z₀ ∈ (D.φ q).symm '' Metric.closedBall (0 : Euc5) (D.R q) →
      v + (D.R p / 2) ^ 2 - 32 * D.ε p ≤ F (O.Φ_N N τ₂ z₀) ∧ D.ε q ≤ D.R p ^ 2 / 1000 := by
    intro τ₂ hτ₂ hav₂ q hqp hqB
    have htr₂ := O.trap_N N z₀ τ₂ hzr hFz0_ge hFz0_le (by linarith [hτ₂.1]) (by linarith [hτ₂.2]) hav₂
    have hreach := O.trap_slab_reach N p z₀ τ₂ (D.BR_sub_slab p ⟨prodEucIso 2 3 (u₀, v₀), hy0_cbR, rfl⟩)
      hzr hFz0_ge hFz0_le (by linarith [hτ₂.1]) (by linarith [hτ₂.2]) hav₂ τ₂
      (by rw [Set.uIcc_of_le hτ₂.1]; exact ⟨hτ₂.1, le_rfl⟩) q (D.BR_sub_slab q hqB)
    have hεq_le : D.ε q ≤ D.R p ^ 2 / 1000 := D.ε_le_near q p hreach.2
    -- Since `O.Φ_N N 0 z₀ ∈ openMorseAnnulus D p` and `O.Φ_N N τ₂ z₀ ∉ B_p` (disjoint from `B_q`!),
    -- take the first exit `τ_ex ∈ (0, τ₂]` from `openMorseAnnulus D p`!
    let Ex : Set ℝ := {s ∈ Set.Icc 0 τ₂ | O.Φ_N N s z₀ ∉ openMorseAnnulus D p}
    have hτ₂_not_ann : O.Φ_N N τ₂ z₀ ∉ openMorseAnnulus D p := fun hann => by
      rcases hann with ⟨y, ⟨hy1, _⟩, hyEq⟩
      exact Set.disjoint_left.mp (D.BR_disj hqp) hqB
        ⟨y, Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy1), hyEq⟩
    have hEx_ne : Ex.Nonempty := ⟨τ₂, ⟨hτ₂.1, le_rfl⟩, hτ₂_not_ann⟩
    have hEx_cl : IsClosed Ex := isClosed_Icc.inter ((isOpen_openMorseAnnulus D p).isClosed_compl.preimage hγ_cont)
    let τ_ex : ℝ := sInf Ex
    have hτex_mem : τ_ex ∈ Ex := hEx_cl.csInf_mem hEx_ne ⟨0, fun _ h => h.1.1⟩
    have hτex_pos : 0 < τ_ex := lt_of_le_of_ne hτex_mem.1.1 fun h0 => by
      have h0' := hτex_mem.2; rw [← h0, O.ΦN_zero N] at h0'; exact h0' hz0_ann
    have hin_Ico : ∀ s ∈ Set.Ico 0 τ_ex, O.Φ_N N s z₀ ∈ openMorseAnnulus D p := fun s hs => by
      by_contra hno
      exact not_lt.mpr (csInf_le (s := Ex) ⟨0, fun _ h => h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hτex_mem.1.2⟩, hno⟩) hs.2
    have hlim := halfBall_closure_of_openAnnulus_limit D p hγ_cont hτex_pos hin_Ico
    have hin_ne0 : ∀ s ∈ Set.Icc 0 τ_ex, O.Φ_N N s z₀ ∈ (D.φ p).symm ''
        (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := fun s hs => by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · rcases hlim with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
        exact ⟨y, ⟨hy1, fun h0 => hy2 (by rw [h0]; exact Metric.mem_ball_self (Real.sqrt_pos.mpr (by positivity)))⟩, hyEq⟩
      · rcases hin_Ico s ⟨hs.1, hlt⟩ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
        exact ⟨y, ⟨Metric.ball_subset_closedBall hy1, fun h0 => hy2 (by rw [h0]; exact Metric.mem_closedBall_self (Real.sqrt_nonneg _))⟩, hyEq⟩
    have hexact := O.morse23_exact_on_segment hF_sm hτex_pos.le
      (fun s hs => (htr₂ s (by rw [Set.uIcc_of_le hτ₂.1]; exact ⟨hs.1, hs.2.trans hτex_mem.1.2⟩)).2.2) hin_ne0
    dsimp only at hexact
    have hmono := hexact.2.1 0 ⟨le_rfl, hτex_pos.le⟩ τ_ex ⟨hτex_pos.le, le_rfl⟩ hτex_pos.le
    have hy0_eq : D.φ p (O.Φ_N N 0 z₀) = prodEucIso 2 3 (u₀, v₀) := by
      rw [O.ΦN_zero N]; exact (D.φ p).right_inv hy0_tgt
    have hu0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).1 = u₀ := by
      rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
    have hv0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).2 = v₀ := by
      rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
    rw [hu0_eq, hv0_eq] at hmono
    rcases hlim with ⟨y_ex, ⟨hy_ex_cb, _⟩, hy_ex_eq⟩
    have hy_ex_tgt : y_ex ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hy_ex_cb)
    have hφ_ex : D.φ p (O.Φ_N N τ_ex z₀) = y_ex := by rw [← hy_ex_eq, (D.φ p).right_inv hy_ex_tgt]
    let u_ex : Euc 2 := ((prodEucIso 2 3).symm y_ex).1
    let v_ex : Euc 3 := ((prodEucIso 2 3).symm y_ex).2
    rw [hφ_ex] at hmono
    have hny_ex_sq : ‖y_ex‖ ^ 2 = ‖u_ex‖ ^ 2 + ‖v_ex‖ ^ 2 := by
      have hiso : prodEucIso 2 3 (u_ex, v_ex) = y_ex := (prodEucIso 2 3).apply_symm_apply y_ex
      rw [← hiso, prodEucIso_norm_sq]
    have hny_ex_eq : ‖y_ex‖ = D.R p / 2 := by
      refine le_antisymm (mem_closedBall_zero_iff.mp hy_ex_cb) ?_
      by_contra hlt; push Not at hlt
      have hgt : Real.sqrt (D.ε p / 4) < ‖y_ex‖ := by
        have hsq : Real.sqrt (D.ε p / 4) ^ 2 < ‖y_ex‖ ^ 2 := by
          rw [Real.sq_sqrt (by positivity), hny_ex_sq]; linarith [sq_nonneg ‖u_ex‖]
        nlinarith [Real.sqrt_nonneg (D.ε p / 4), norm_nonneg y_ex]
      exact hτex_mem.2 ⟨y_ex, ⟨Metric.mem_ball.mpr (by rwa [dist_zero_right]),
        fun h => not_lt.mpr (by simpa [Metric.mem_closedBall, dist_zero_right] using h) hgt⟩, hy_ex_eq⟩
    have hF_ex : v + (D.R p / 2) ^ 2 - 32 * D.ε p ≤ F (O.Φ_N N τ_ex z₀) := by
      have hq := D.φ_quad p y_ex hy_ex_tgt
      rw [hy_ex_eq] at hq
      have hiso : prodEucIso 2 3 (u_ex, v_ex) = y_ex := (prodEucIso 2 3).apply_symm_apply y_ex
      rw [← hiso, morseQuad_prodEucIso_23] at hq
      unfold morseModel at hq
      rw [hny_ex_eq] at hny_ex_sq
      rw [hq]
      linarith
    have hF_ex_val := (htr₂ τ_ex (by rw [Set.uIcc_of_le hτ₂.1]; exact ⟨hτex_pos.le, hτex_mem.1.2⟩)).2.1
    have hF_2_val := (htr₂ τ₂ (by rw [Set.uIcc_of_le hτ₂.1]; exact ⟨hτ₂.1, le_rfl⟩)).2.1
    exact ⟨by linarith [hτex_mem.1.2], hεq_le⟩
  -- Now `∀ τ ∈ [0, t_top], O.Φ_N N τ z₀ ∉ clObsSet D`:
  have havoid_all : ∀ τ ∈ Set.Icc 0 t_top, O.Φ_N N τ z₀ ∉ clObsSet D := by
    by_contra hnot; push Not at hnot
    let Hit : Set ℝ := {τ ∈ Set.Icc 0 t_top | O.Φ_N N τ z₀ ∈ clObsSet D}
    have hHit_ne : Hit.Nonempty := by rcases hnot with ⟨τ, hτ, hmem⟩; exact ⟨τ, hτ, hmem⟩
    have hHit_cl : IsClosed Hit :=
      isClosed_Icc.inter ((isClosed_clObsSet hr_cont hslab_mono hslab_unbdd hδ_pos D).preimage hγ_cont)
    let τ₂ : ℝ := sInf Hit
    have hτ₂_mem : τ₂ ∈ Hit := hHit_cl.csInf_mem hHit_ne ⟨0, fun _ h => h.1.1⟩
    have hτ₂_gt_hi : t_hi < τ₂ := by
      by_contra hle; push Not at hle
      rcases hstay_hi τ₂ ⟨hτ₂_mem.1.1, hle⟩ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
      have h1 := hτ₂_mem.2
      rw [← hyEq, mem_clObsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy1))] at h1
      exact hy2 h1
    have hav₂ : ∀ s ∈ Set.uIcc 0 τ₂, O.Φ_N N s z₀ ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_le hτ₂_mem.1.1] at hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · -- At `τ₂`, `O.Φ_N N τ₂ z₀ ∉ obsSet D` since `obsSet D` is open and `s < τ₂` avoids `clObsSet D`!
        intro hobs
        have hev := hγ_cont.continuousAt.eventually ((isOpen_obsSet D).mem_nhds hobs)
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
        let s' : ℝ := max 0 (τ₂ - δ / 2)
        have hs'_lt : s' < τ₂ := max_lt (by linarith) (by linarith)
        have hs'_dist : dist s' τ₂ < δ := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          have : τ₂ - δ / 2 ≤ s' := le_max_right _ _
          linarith
        have hs'_hit : s' ∈ Hit :=
          ⟨⟨le_max_left _ _, hs'_lt.le.trans hτ₂_mem.1.2⟩, obsSet_subset_clObsSet D (hδ_sub hs'_dist)⟩
        exact not_lt.mpr (csInf_le (s := Hit) ⟨0, fun _ h => h.1.1⟩ hs'_hit) hs'_lt
      · intro hobs
        exact not_lt.mpr (csInf_le (s := Hit) ⟨0, fun _ h => h.1.1⟩
          ⟨⟨hs.1, hlt.le.trans hτ₂_mem.1.2⟩, obsSet_subset_clObsSet D hobs⟩) hlt
    have htr₂ := O.trap_N N z₀ τ₂ hzr hFz0_ge hFz0_le (by linarith [hτ₂_mem.1.1]) (by linarith [hτ₂_mem.1.2]) hav₂
    rcases Set.mem_iUnion.mp hτ₂_mem.2 with ⟨q, yq, hyq_cb, hyq_eq⟩
    have hyq_cbR : yq ∈ Metric.closedBall (0 : Euc5) (D.R q) :=
      Metric.closedBall_subset_closedBall (by linarith [sqrt_eps_div_four_lt_half_R D q, D.R_pos q]) hyq_cb
    have hFq_le : F (O.Φ_N N τ₂ z₀) ≤ v + D.ε q / 4 := by
      rw [← hyq_eq, D.φ_quad q yq (D.cbR_sub_tgt q hyq_cbR), morseQuad_eq_pos_sub_neg]
      have hny : ‖yq‖ ≤ Real.sqrt (D.ε q / 4) := mem_closedBall_zero_iff.mp hyq_cb
      have hysq : ‖yq‖ ^ 2 ≤ D.ε q / 4 := by
        have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ D.ε q / 4 by linarith [D.ε_pos q])
        nlinarith [norm_nonneg yq, Real.sqrt_nonneg (D.ε q / 4)]
      have hsum : negNormSq 2 5 yq + posNormSq 2 5 yq = ‖yq‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
        simp [negNormSq, posNormSq, Finset.sum_filter, Fin.sum_univ_five, Real.norm_eq_abs]; ring
      have hneg_nn : 0 ≤ negNormSq 2 5 yq := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    by_cases hqp : q = p
    · subst hqp
      have hF_hi : v + 10 * D.ε q < F (O.Φ_N N τ₂ z₀) := by
        have h1 := (htr₂ τ₂ (by rw [Set.uIcc_of_le hτ₂_mem.1.1]; exact ⟨hτ₂_mem.1.1, le_rfl⟩)).2.1
        dsimp only [t_hi] at hτ₂_gt_hi; linarith
      linarith [D.ε_pos q]
    · obtain ⟨hF_ge, hεq_le⟩ := hcross_other_height τ₂ hτ₂_mem.1 hav₂ q hqp ⟨yq, hyq_cbR, hyq_eq⟩
      nlinarith [D.ε_pos q]
  refine ⟨ht_hi_nn, ht_hi_le, hstay_hi, hland_hi, havoid_all, ?_⟩
  -- Step 4: Disjointness from `{‖uq‖² ≤ 16 * D.ε q, ‖vq‖² ≤ D.ε q}` for ALL `q ≠ p`!
  intro τ hτ q hqp uq vq huq hvq hEq
  have hεq := D.ε_pos q; have hεqR := D.ε_le_R q; have hRq := D.R_pos q
  have hyq_cbR : prodEucIso 2 3 (uq, vq) ∈ Metric.closedBall (0 : Euc5) (D.R q) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖prodEucIso 2 3 (uq, vq)‖ ^ 2 ≤ 17 * D.ε q := by rw [prodEucIso_norm_sq]; linarith
    nlinarith [norm_nonneg (prodEucIso 2 3 (uq, vq))]
  have havτ : ∀ s ∈ Set.uIcc 0 τ, O.Φ_N N s z₀ ∉ obsSet D := fun s hs => by
    rw [Set.uIcc_of_le hτ.1] at hs
    exact fun h => havoid_all s ⟨hs.1, hs.2.trans hτ.2⟩ (obsSet_subset_clObsSet D h)
  obtain ⟨hF_ge, hεq_le⟩ := hcross_other_height τ hτ havτ q hqp ⟨prodEucIso 2 3 (uq, vq), hyq_cbR, hEq.symm⟩
  have hFq_le : F (O.Φ_N N τ z₀) ≤ v + D.ε q := by
    rw [hEq, D.φ_quad q _ (D.cbR_sub_tgt q hyq_cbR), morseQuad_prodEucIso_23]
    unfold morseModel; linarith [sq_nonneg ‖uq‖]
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Inner Buffer Downward Lemma (`down_from_rawTubePt_inner_buffer`)**:
For `‖w.1‖ ≤ 1`, flowing DOWN from `rawTubePt D p w θ` by `τ ∈ [-(D.ε p / 2), 0]` stays
strictly inside `openMorseAnnulus D p` (hence avoids `clObsSet D`)! -/
private theorem down_from_rawTubePt_inner_buffer
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D)
    (p : CritInStrip5D F a b)
    (w : Metric.closedBall (0 : Euc 2) 2) (hw1 : ‖w.1‖ ≤ 1) (θ : unitSphere 3)
    {N : ℕ} (hzr : r_sm (rawTubePt D p w θ) < slabCut (2 * N + 2)) :
    ∀ τ ∈ Set.Icc (-(D.ε p / 2)) 0, O.Φ_N N τ (rawTubePt D p w θ) ∈ openMorseAnnulus D p := by
  let z₀ : X := rawTubePt D p w θ
  let u₀ : Euc 2 := Real.sqrt (2 * D.ε p) • w.1
  let v₀ : Euc 3 := Real.sqrt (D.ε p) • θ.1
  have hε := D.ε_pos p; have hεR := D.ε_le_R p; have hεgap := D.ε_le_gap p; have hRp := D.R_pos p
  have hu0_sq : ‖u₀‖ ^ 2 = 2 * D.ε p * ‖w.1‖ ^ 2 := (rawTubePt_coord_norm_sq D p w θ).1
  have hv0_sq : ‖v₀‖ ^ 2 = D.ε p := (rawTubePt_coord_norm_sq D p w θ).2.1
  have hwsq : ‖w.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w.1]
  have hy0_ball : prodEucIso 2 3 (u₀, v₀) ∈ Metric.ball (0 : Euc5) (D.R p / 2) :=
    rawTubePt_mem_halfBall D p w θ
  have hy0_tgt : prodEucIso 2 3 (u₀, v₀) ∈ (D.φ p).target :=
    D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy0_ball))
  have hz0_ann : z₀ ∈ openMorseAnnulus D p := by
    refine ⟨prodEucIso 2 3 (u₀, v₀), ⟨hy0_ball, ?_⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, not_le]
    have hsq : Real.sqrt (D.ε p / 4) ^ 2 < ‖prodEucIso 2 3 (u₀, v₀)‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity), prodEucIso_norm_sq, hv0_sq]; linarith [sq_nonneg ‖u₀‖]
    nlinarith [Real.sqrt_nonneg (D.ε p / 4), norm_nonneg (prodEucIso 2 3 (u₀, v₀))]
  have hFz0 : F z₀ = v + D.ε p * (1 - 2 * ‖w.1‖ ^ 2) := F_rawTubePt D p w θ
  have hFz0_ge : a + D.ε p / 2 ≤ F z₀ := by
    have : D.ε p ≤ (v - a) / 4000 := hεgap.trans (by linarith [min_le_left (v - a) (b - v)])
    nlinarith
  have hFz0_le : F z₀ ≤ b := by
    have : D.ε p ≤ (b - v) / 4000 := hεgap.trans (by linarith [min_le_right (v - a) (b - v)])
    nlinarith [sq_nonneg ‖w.1‖]
  have hγ_cont : Continuous (fun τ => O.Φ_N N τ z₀) :=
    (O.ΦN_sm N).continuous.comp (continuous_id.prodMk continuous_const)
  by_contra hnot; push Not at hnot
  let Bad : Set ℝ := {τ ∈ Set.Icc (-(D.ε p / 2)) 0 | O.Φ_N N τ z₀ ∉ openMorseAnnulus D p}
  have hBad_ne : Bad.Nonempty := by rcases hnot with ⟨τ, hτ, hno⟩; exact ⟨τ, hτ, hno⟩
  have hBad_cl : IsClosed Bad := isClosed_Icc.inter ((isOpen_openMorseAnnulus D p).isClosed_compl.preimage hγ_cont)
  let τ₁ : ℝ := sSup Bad
  have hτ₁_mem : τ₁ ∈ Bad := hBad_cl.csSup_mem hBad_ne ⟨0, fun _ h => h.1.2⟩
  have hτ₁_neg : τ₁ < 0 := lt_of_le_of_ne hτ₁_mem.1.2 fun h0 => by
    have h0' := hτ₁_mem.2; rw [h0, O.ΦN_zero N] at h0'; exact h0' hz0_ann
  have hin_Ioc : ∀ τ ∈ Set.Ioc τ₁ 0, O.Φ_N N τ z₀ ∈ openMorseAnnulus D p := fun τ hτ => by
    by_contra hno
    exact not_lt.mpr (le_csSup (s := Bad) ⟨0, fun _ h => h.1.2⟩ ⟨⟨hτ₁_mem.1.1.trans hτ.1.le, hτ.2⟩, hno⟩) hτ.1
  have hlim := halfBall_closure_of_openAnnulus_limit_left D p hγ_cont hτ₁_neg hin_Ioc
  have hin_cb : ∀ τ ∈ Set.Icc τ₁ 0, O.Φ_N N τ z₀ ∈ (D.φ p).symm ''
      (Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4))) := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.1 with rfl | hlt
    · exact hlim
    · rcases hin_Ioc τ ⟨hlt, hτ.2⟩ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
      exact ⟨y, ⟨Metric.ball_subset_closedBall hy1, fun h => hy2 (Metric.ball_subset_closedBall h)⟩, hyEq⟩
  have havoid : ∀ τ ∈ Set.uIcc 0 τ₁, O.Φ_N N τ z₀ ∉ obsSet D := fun τ hτ => by
    rw [Set.uIcc_of_ge hτ₁_neg.le] at hτ
    rcases hin_cb τ hτ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
    rw [← hyEq, mem_obsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) hy1)]
    exact hy2
  have htr := O.trap_N N z₀ τ₁ hzr (by linarith) hFz0_le (by linarith [hτ₁_mem.1.1]) (by linarith) havoid
  have hin_ne0 : ∀ τ ∈ Set.Icc τ₁ 0, O.Φ_N N τ z₀ ∈ (D.φ p).symm ''
      (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := fun τ hτ => by
    rcases hin_cb τ hτ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
    exact ⟨y, ⟨hy1, fun h0 => hy2 (by rw [h0]; exact Metric.mem_ball_self (Real.sqrt_pos.mpr (by positivity)))⟩, hyEq⟩
  have hexact := O.morse23_exact_on_segment hF_sm hτ₁_neg.le
    (fun τ hτ => (htr τ (by rwa [Set.uIcc_of_ge hτ₁_neg.le])).2.2) hin_ne0
  dsimp only at hexact
  have hmono := hexact.2.1 τ₁ ⟨le_rfl, hτ₁_neg.le⟩ 0 ⟨hτ₁_neg.le, le_rfl⟩ hτ₁_neg.le
  have hy0_eq : D.φ p (O.Φ_N N 0 z₀) = prodEucIso 2 3 (u₀, v₀) := by
    rw [O.ΦN_zero N]; exact (D.φ p).right_inv hy0_tgt
  have hu0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).1 = u₀ := by
    rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
  have hv0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).2 = v₀ := by
    rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
  rw [hu0_eq, hv0_eq] at hmono
  rcases hlim with ⟨y₁, ⟨hy₁_cb, _⟩, hy₁_eq⟩
  have hy₁_tgt : y₁ ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hy₁_cb)
  have hφ₁ : D.φ p (O.Φ_N N τ₁ z₀) = y₁ := by rw [← hy₁_eq, (D.φ p).right_inv hy₁_tgt]
  let u₁ : Euc 2 := ((prodEucIso 2 3).symm y₁).1
  let v₁ : Euc 3 := ((prodEucIso 2 3).symm y₁).2
  rw [hφ₁] at hmono
  have hF1 : F (O.Φ_N N τ₁ z₀) = F z₀ + τ₁ :=
    (htr τ₁ (by rw [Set.uIcc_of_ge hτ₁_neg.le]; exact ⟨le_rfl, hτ₁_neg.le⟩)).2.1
  have hmod1 : -‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 = D.ε p - ‖u₀‖ ^ 2 + τ₁ := by
    have hq := D.φ_quad p y₁ hy₁_tgt
    rw [hy₁_eq, hF1, hFz0] at hq
    have hiso : prodEucIso 2 3 (u₁, v₁) = y₁ := (prodEucIso 2 3).apply_symm_apply y₁
    rw [← hiso, morseQuad_prodEucIso_23] at hq
    unfold morseModel at hq; linarith
  have hny1_sq : ‖y₁‖ ^ 2 = ‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 := by
    have hiso : prodEucIso 2 3 (u₁, v₁) = y₁ := (prodEucIso 2 3).apply_symm_apply y₁
    rw [← hiso, prodEucIso_norm_sq]
  -- Exact bounds: `‖y₁‖² = 2‖u₁‖² + D.ε p - ‖u₀‖² + τ₁ ≥ ‖u₀‖² + D.ε p / 2 ≥ D.ε p / 2 > D.ε p / 4`
  -- AND `‖u₁‖² = ‖v₁‖² - (D.ε p - ‖u₀‖² + τ₁) ≤ D.ε p + ‖u₀‖² - D.ε p + D.ε p / 2 ≤ 2.5 * D.ε p`,
  -- so `‖y₁‖² ≤ 3.5 * D.ε p < (D.R p / 2)²`!
  have hny1_gt : Real.sqrt (D.ε p / 4) < ‖y₁‖ := by
    have hsq : Real.sqrt (D.ε p / 4) ^ 2 < ‖y₁‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith [hτ₁_mem.1.1, sq_nonneg ‖u₀‖]
    nlinarith [Real.sqrt_nonneg (D.ε p / 4), norm_nonneg y₁]
  have hny1_lt : ‖y₁‖ < D.R p / 2 := by
    have hsq : ‖y₁‖ ^ 2 < (D.R p / 2) ^ 2 := by nlinarith [hτ₁_mem.1.1]
    nlinarith [norm_nonneg y₁]
  exact hτ₁_mem.2 ⟨y₁, ⟨Metric.mem_ball.mpr (by rwa [dist_zero_right]),
    fun h => not_lt.mpr (by simpa [Metric.mem_closedBall, dist_zero_right] using h) hny1_gt⟩, hy₁_eq⟩

set_option maxHeartbeats 1200000 in
/-- **Master Downward Lemma (`down_from_lower_coords_exact`)**:
Unified downward theorem covering BOTH every attaching point `rawAttachPt D p q` AND every outer
belt-annulus point `rawTubePt D p w θ` (`1 ≤ ‖w.1‖ ≤ 2`)!
Whenever `D.ε p ≤ ‖u₀‖² ≤ 8 * D.ε p`, `‖v₀‖² ≤ D.ε p`, and `morseModel 2 3 (u₀, v₀) ≤ -D.ε p`:
flowing DOWN from `z₀ := (D.φ p).symm (prodEucIso 2 3 (u₀, v₀))` ALL THE WAY to `a` avoids
`clObsSet D`, never hits ANY `rawHandle2 D q` for `q ≠ p`, and for `τ < 0` never hits `rawHandle2 D p`! -/
private theorem down_from_lower_coords_exact
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D)
    (p : CritInStrip5D F a b)
    {u₀ : Euc 2} {v₀ : Euc 3}
    (hu₀_lo : D.ε p ≤ ‖u₀‖ ^ 2) (hu₀_hi : ‖u₀‖ ^ 2 ≤ 8 * D.ε p)
    (hv₀_hi : ‖v₀‖ ^ 2 ≤ D.ε p) (hmod0 : morseModel 2 3 (u₀, v₀) ≤ -D.ε p)
    {N : ℕ} (hzr : r_sm ((D.φ p).symm (prodEucIso 2 3 (u₀, v₀))) < slabCut (2 * N + 2)) :
    let z₀ : X := (D.φ p).symm (prodEucIso 2 3 (u₀, v₀))
    let t_bot : ℝ := a - F z₀
    t_bot ≤ 0 ∧
    (∀ τ ∈ Set.Icc t_bot 0, O.Φ_N N τ z₀ ∉ clObsSet D) ∧
    (∀ τ ∈ Set.Icc t_bot 0, ∀ q : CritInStrip5D F a b, q ≠ p → O.Φ_N N τ z₀ ∉ rawHandle2 D q) ∧
    (∀ τ ∈ Set.Ico t_bot 0, O.Φ_N N τ z₀ ∉ rawHandle2 D p) := by
  intro z₀ t_bot
  have hε := D.ε_pos p; have hεR := D.ε_le_R p; have hεgap := D.ε_le_gap p; have hRp := D.R_pos p
  have hy0_sq : ‖prodEucIso 2 3 (u₀, v₀)‖ ^ 2 ≤ 9 * D.ε p := by rw [prodEucIso_norm_sq]; linarith
  have hy0_ball : prodEucIso 2 3 (u₀, v₀) ∈ Metric.ball (0 : Euc5) (D.R p / 2) := by
    rw [Metric.mem_ball, dist_zero_right]; nlinarith [norm_nonneg (prodEucIso 2 3 (u₀, v₀))]
  have hy0_cbR : prodEucIso 2 3 (u₀, v₀) ∈ Metric.closedBall (0 : Euc5) (D.R p) :=
    Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy0_ball)
  have hy0_tgt : prodEucIso 2 3 (u₀, v₀) ∈ (D.φ p).target := D.cbR_sub_tgt p hy0_cbR
  have hz0_ann : z₀ ∈ openMorseAnnulus D p := by
    refine ⟨prodEucIso 2 3 (u₀, v₀), ⟨hy0_ball, ?_⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, not_le]
    have hsq : Real.sqrt (D.ε p / 4) ^ 2 < ‖prodEucIso 2 3 (u₀, v₀)‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity), prodEucIso_norm_sq]; linarith [sq_nonneg ‖v₀‖]
    nlinarith [Real.sqrt_nonneg (D.ε p / 4), norm_nonneg (prodEucIso 2 3 (u₀, v₀))]
  have hFz0 : F z₀ = v + morseModel 2 3 (u₀, v₀) := by
    change F ((D.φ p).symm (prodEucIso 2 3 (u₀, v₀))) = _
    rw [D.φ_quad p _ hy0_tgt, morseQuad_prodEucIso_23]
  have hFz0_le_v : F z₀ ≤ v - D.ε p := by linarith
  have hFz0_ge : a ≤ F z₀ := by
    have : D.ε p ≤ (v - a) / 4000 := hεgap.trans (by linarith [min_le_left (v - a) (b - v)])
    unfold morseModel at hFz0; linarith [sq_nonneg ‖v₀‖]
  have hFz0_le : F z₀ ≤ b := by linarith
  have ht_bot_le : t_bot ≤ 0 := by dsimp only [t_bot]; linarith
  have hγ_cont : Continuous (fun τ => O.Φ_N N τ z₀) :=
    (O.ΦN_sm N).continuous.comp (continuous_id.prodMk continuous_const)
  -- Helper: while avoiding `obsSet D` on `[τ₂, 0]`, if `O.Φ_N N τ₂ z₀ ∈ B_q` (`q ≠ p`),
  -- then `F (O.Φ_N N τ₂ z₀) ≤ v - (D.R p / 2)² + 2 * D.ε p` AND `D.ε q ≤ D.R p² / 1000`!
  have hcross_other : ∀ (τ₂ : ℝ), τ₂ ∈ Set.Icc t_bot 0 →
      (∀ s ∈ Set.uIcc 0 τ₂, O.Φ_N N s z₀ ∉ obsSet D) →
      ∀ q : CritInStrip5D F a b, q ≠ p →
      O.Φ_N N τ₂ z₀ ∈ (D.φ q).symm '' Metric.closedBall (0 : Euc5) (D.R q) →
      F (O.Φ_N N τ₂ z₀) ≤ v - (D.R p / 2) ^ 2 + 2 * D.ε p ∧ D.ε q ≤ D.R p ^ 2 / 1000 := by
    intro τ₂ hτ₂ hav₂ q hqp hqB
    have htr₂ := O.trap_N N z₀ τ₂ hzr hFz0_ge hFz0_le (by linarith [hτ₂.1]) (by linarith [hτ₂.2]) hav₂
    have hreach := O.trap_slab_reach N p z₀ τ₂ (D.BR_sub_slab p ⟨prodEucIso 2 3 (u₀, v₀), hy0_cbR, rfl⟩)
      hzr hFz0_ge hFz0_le (by linarith [hτ₂.1]) (by linarith [hτ₂.2]) hav₂ τ₂
      (by rw [Set.uIcc_of_ge hτ₂.2]; exact ⟨le_rfl, hτ₂.2⟩) q (D.BR_sub_slab q hqB)
    have hεq_le : D.ε q ≤ D.R p ^ 2 / 1000 := D.ε_le_near q p hreach.2
    let Ex : Set ℝ := {s ∈ Set.Icc τ₂ 0 | O.Φ_N N s z₀ ∉ openMorseAnnulus D p}
    have hτ₂_not_ann : O.Φ_N N τ₂ z₀ ∉ openMorseAnnulus D p := fun hann => by
      rcases hann with ⟨y, ⟨hy1, _⟩, hyEq⟩
      exact Set.disjoint_left.mp (D.BR_disj hqp) hqB
        ⟨y, Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy1), hyEq⟩
    have hEx_ne : Ex.Nonempty := ⟨τ₂, ⟨le_rfl, hτ₂.2⟩, hτ₂_not_ann⟩
    have hEx_cl : IsClosed Ex := isClosed_Icc.inter ((isOpen_openMorseAnnulus D p).isClosed_compl.preimage hγ_cont)
    let τ_ex : ℝ := sSup Ex
    have hτex_mem : τ_ex ∈ Ex := hEx_cl.csSup_mem hEx_ne ⟨0, fun _ h => h.1.2⟩
    have hτex_neg : τ_ex < 0 := lt_of_le_of_ne hτex_mem.1.2 fun h0 => by
      have h0' := hτex_mem.2; rw [h0, O.ΦN_zero N] at h0'; exact h0' hz0_ann
    have hin_Ioc : ∀ s ∈ Set.Ioc τ_ex 0, O.Φ_N N s z₀ ∈ openMorseAnnulus D p := fun s hs => by
      by_contra hno
      exact not_lt.mpr (le_csSup (s := Ex) ⟨0, fun _ h => h.1.2⟩ ⟨⟨hτex_mem.1.1.trans hs.1.le, hs.2⟩, hno⟩) hs.1
    have hlim := halfBall_closure_of_openAnnulus_limit_left D p hγ_cont hτex_neg hin_Ioc
    have hin_ne0 : ∀ s ∈ Set.Icc τ_ex 0, O.Φ_N N s z₀ ∈ (D.φ p).symm ''
        (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := fun s hs => by
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · rcases hlim with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
        exact ⟨y, ⟨hy1, fun h0 => hy2 (by rw [h0]; exact Metric.mem_ball_self (Real.sqrt_pos.mpr (by positivity)))⟩, hyEq⟩
      · rcases hin_Ioc s ⟨hlt, hs.2⟩ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
        exact ⟨y, ⟨Metric.ball_subset_closedBall hy1, fun h0 => hy2 (by rw [h0]; exact Metric.mem_closedBall_self (Real.sqrt_nonneg _))⟩, hyEq⟩
    have hexact := O.morse23_exact_on_segment hF_sm hτex_neg.le
      (fun s hs => (htr₂ s (by rw [Set.uIcc_of_ge hτ₂.2]; exact ⟨hτex_mem.1.1.trans hs.1, hs.2⟩)).2.2) hin_ne0
    dsimp only at hexact
    have hmono := hexact.2.1 τ_ex ⟨le_rfl, hτex_neg.le⟩ 0 ⟨hτex_neg.le, le_rfl⟩ hτex_neg.le
    have hy0_eq : D.φ p (O.Φ_N N 0 z₀) = prodEucIso 2 3 (u₀, v₀) := by
      rw [O.ΦN_zero N]; exact (D.φ p).right_inv hy0_tgt
    have hu0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).1 = u₀ := by
      rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
    have hv0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).2 = v₀ := by
      rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
    rw [hu0_eq, hv0_eq] at hmono
    rcases hlim with ⟨y_ex, ⟨hy_ex_cb, _⟩, hy_ex_eq⟩
    have hy_ex_tgt : y_ex ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hy_ex_cb)
    have hφ_ex : D.φ p (O.Φ_N N τ_ex z₀) = y_ex := by rw [← hy_ex_eq, (D.φ p).right_inv hy_ex_tgt]
    let u_ex : Euc 2 := ((prodEucIso 2 3).symm y_ex).1
    let v_ex : Euc 3 := ((prodEucIso 2 3).symm y_ex).2
    rw [hφ_ex] at hmono
    have hny_ex_sq : ‖y_ex‖ ^ 2 = ‖u_ex‖ ^ 2 + ‖v_ex‖ ^ 2 := by
      have hiso : prodEucIso 2 3 (u_ex, v_ex) = y_ex := (prodEucIso 2 3).apply_symm_apply y_ex
      rw [← hiso, prodEucIso_norm_sq]
    have hny_ex_eq : ‖y_ex‖ = D.R p / 2 := by
      refine le_antisymm (mem_closedBall_zero_iff.mp hy_ex_cb) ?_
      by_contra hlt; push Not at hlt
      have hgt : Real.sqrt (D.ε p / 4) < ‖y_ex‖ := by
        have hsq : Real.sqrt (D.ε p / 4) ^ 2 < ‖y_ex‖ ^ 2 := by
          rw [Real.sq_sqrt (by positivity), hny_ex_sq]; linarith [sq_nonneg ‖v_ex‖]
        nlinarith [Real.sqrt_nonneg (D.ε p / 4), norm_nonneg y_ex]
      exact hτex_mem.2 ⟨y_ex, ⟨Metric.mem_ball.mpr (by rwa [dist_zero_right]),
        fun h => not_lt.mpr (by simpa [Metric.mem_closedBall, dist_zero_right] using h) hgt⟩, hy_ex_eq⟩
    have hF_ex : F (O.Φ_N N τ_ex z₀) ≤ v - (D.R p / 2) ^ 2 + 2 * D.ε p := by
      have hq := D.φ_quad p y_ex hy_ex_tgt
      rw [hy_ex_eq] at hq
      have hiso : prodEucIso 2 3 (u_ex, v_ex) = y_ex := (prodEucIso 2 3).apply_symm_apply y_ex
      rw [← hiso, morseQuad_prodEucIso_23] at hq
      unfold morseModel at hq
      rw [hny_ex_eq] at hny_ex_sq
      rw [hq]
      linarith
    have hF_ex_val := (htr₂ τ_ex (by rw [Set.uIcc_of_ge hτ₂.2]; exact ⟨hτex_mem.1.1, hτex_neg.le⟩)).2.1
    have hF_2_val := (htr₂ τ₂ (by rw [Set.uIcc_of_ge hτ₂.2]; exact ⟨le_rfl, hτ₂.2⟩)).2.1
    exact ⟨by linarith [hτex_mem.1.1], hεq_le⟩
  -- Prove `∀ τ ∈ [t_bot, 0], O.Φ_N N τ z₀ ∉ clObsSet D`:
  have havoid_all : ∀ τ ∈ Set.Icc t_bot 0, O.Φ_N N τ z₀ ∉ clObsSet D := by
    by_contra hnot; push Not at hnot
    let Hit : Set ℝ := {τ ∈ Set.Icc t_bot 0 | O.Φ_N N τ z₀ ∈ clObsSet D}
    have hHit_ne : Hit.Nonempty := by rcases hnot with ⟨τ, hτ, hmem⟩; exact ⟨τ, hτ, hmem⟩
    have hHit_cl : IsClosed Hit :=
      isClosed_Icc.inter ((isClosed_clObsSet hr_cont hslab_mono hslab_unbdd hδ_pos D).preimage hγ_cont)
    let τ₂ : ℝ := sSup Hit
    have hτ₂_mem : τ₂ ∈ Hit := hHit_cl.csSup_mem hHit_ne ⟨0, fun _ h => h.1.2⟩
    have hτ₂_neg : τ₂ < 0 := lt_of_le_of_ne hτ₂_mem.1.2 fun h0 => by
      have h0' := hτ₂_mem.2; rw [h0, O.ΦN_zero N] at h0'
      rcases hz0_ann with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
      rw [← hyEq, mem_clObsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy1))] at h0'
      exact hy2 h0'
    have hav₂ : ∀ s ∈ Set.uIcc 0 τ₂, O.Φ_N N s z₀ ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge hτ₂_neg.le] at hs
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · intro hobs
        have hev := hγ_cont.continuousAt.eventually ((isOpen_obsSet D).mem_nhds hobs)
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
        let s' : ℝ := min 0 (τ₂ + δ / 2)
        have hs'_gt : τ₂ < s' := lt_min hτ₂_neg (by linarith)
        have hs'_dist : dist s' τ₂ < δ := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          have : s' ≤ τ₂ + δ / 2 := min_le_right _ _
          linarith
        have hs'_hit : s' ∈ Hit :=
          ⟨⟨hτ₂_mem.1.1.trans hs'_gt.le, min_le_left _ _⟩, obsSet_subset_clObsSet D (hδ_sub hs'_dist)⟩
        exact not_lt.mpr (le_csSup (s := Hit) ⟨0, fun _ h => h.1.2⟩ hs'_hit) hs'_gt
      · intro hobs
        exact not_lt.mpr (le_csSup (s := Hit) ⟨0, fun _ h => h.1.2⟩
          ⟨⟨hτ₂_mem.1.1.trans hlt.le, hs.2⟩, obsSet_subset_clObsSet D hobs⟩) hlt
    have htr₂ := O.trap_N N z₀ τ₂ hzr hFz0_ge hFz0_le (by linarith [hτ₂_mem.1.1]) (by linarith [hτ₂_mem.1.2]) hav₂
    rcases Set.mem_iUnion.mp hτ₂_mem.2 with ⟨q, yq, hyq_cb, hyq_eq⟩
    have hyq_cbR : yq ∈ Metric.closedBall (0 : Euc5) (D.R q) :=
      Metric.closedBall_subset_closedBall (by linarith [sqrt_eps_div_four_lt_half_R D q, D.R_pos q]) hyq_cb
    have hFq_ge : v - D.ε q / 4 ≤ F (O.Φ_N N τ₂ z₀) := by
      rw [← hyq_eq, D.φ_quad q yq (D.cbR_sub_tgt q hyq_cbR), morseQuad_eq_pos_sub_neg]
      have hny : ‖yq‖ ≤ Real.sqrt (D.ε q / 4) := mem_closedBall_zero_iff.mp hyq_cb
      have hysq : ‖yq‖ ^ 2 ≤ D.ε q / 4 := by
        have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ D.ε q / 4 by linarith [D.ε_pos q])
        nlinarith [norm_nonneg yq, Real.sqrt_nonneg (D.ε q / 4)]
      have hsum : negNormSq 2 5 yq + posNormSq 2 5 yq = ‖yq‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
        simp [negNormSq, posNormSq, Finset.sum_filter, Fin.sum_univ_five, Real.norm_eq_abs]; ring
      have hpos_nn : 0 ≤ posNormSq 2 5 yq := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    by_cases hqp : q = p
    · subst hqp
      have hF2 : F (O.Φ_N N τ₂ z₀) < v - D.ε q := by
        have h1 := (htr₂ τ₂ (by rw [Set.uIcc_of_ge hτ₂_neg.le]; exact ⟨le_rfl, hτ₂_neg.le⟩)).2.1
        linarith
      linarith [D.ε_pos q]
    · obtain ⟨hF_le, hεq_le⟩ := hcross_other τ₂ hτ₂_mem.1 hav₂ q hqp ⟨yq, hyq_cbR, hyq_eq⟩
      nlinarith [D.ε_pos q]
  have htr_all := O.trap_N N z₀ t_bot hzr hFz0_ge hFz0_le (by dsimp only [t_bot]; linarith) (by linarith)
    (fun s hs => by rw [Set.uIcc_of_ge ht_bot_le] at hs; exact fun h => havoid_all s hs (obsSet_subset_clObsSet D h))
  refine ⟨ht_bot_le, havoid_all, ?_, ?_⟩
  · intro τ hτ q hqp hqH
    have havτ : ∀ s ∈ Set.uIcc 0 τ, O.Φ_N N s z₀ ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge hτ.2] at hs
      exact fun h => havoid_all s ⟨hτ.1.trans hs.1, hs.2⟩ (obsSet_subset_clObsSet D h)
    have hqB : O.Φ_N N τ z₀ ∈ (D.φ q).symm '' Metric.closedBall (0 : Euc5) (D.R q) := by
      rcases rawHandle2_sub_halfBall D q hqH with ⟨y, hy, hyEq⟩
      exact ⟨y, Metric.closedBall_subset_closedBall (by linarith [D.R_pos q]) (Metric.ball_subset_closedBall hy), hyEq⟩
    obtain ⟨hF_le, hεq_le⟩ := hcross_other τ hτ havτ q hqp hqB
    have hF_ge := (rawHandle2_F_bounds D q hqH).1
    nlinarith [D.ε_pos q]
  · intro τ hτ hpH
    have hFτ : F (O.Φ_N N τ z₀) = F z₀ + τ :=
      (htr_all τ (by rw [Set.uIcc_of_ge ht_bot_le]; exact ⟨hτ.1, hτ.2.le⟩)).2.1
    have hF_ge := (rawHandle2_F_bounds D p hpH).1
    linarith [hτ.2]

private theorem down_from_rawAttachPt_exact
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D)
    (p : CritInStrip5D F a b) (q : ModelA2)
    {N : ℕ} (hzr : r_sm (rawAttachPt D p q) < slabCut (2 * N + 2)) :
    a - (v - D.ε p) ≤ 0 ∧
    (∀ τ ∈ Set.Icc (a - (v - D.ε p)) 0, O.Φ_N N τ (rawAttachPt D p q) ∉ clObsSet D) ∧
    (∀ τ ∈ Set.Icc (a - (v - D.ε p)) 0, ∀ q' : CritInStrip5D F a b, q' ≠ p →
      O.Φ_N N τ (rawAttachPt D p q) ∉ rawHandle2 D q') ∧
    (∀ τ ∈ Set.Ico (a - (v - D.ε p)) 0, O.Φ_N N τ (rawAttachPt D p q) ∉ rawHandle2 D p) := by
  let pt := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩
  have hmod : morseModel 2 3 pt.1 = -D.ε p := by
    have h := (stdHandle23HomeoModelH2Cap_attach (D.ε_pos p) pt).mp
    rw [(stdHandle23HomeoModelH2Cap (D.ε_pos p)).apply_symm_apply] at h; exact h q.2
  have hv_le : ‖pt.1.2‖ ^ 2 ≤ D.ε p := pt.2.2
  have hu_lo : D.ε p ≤ ‖pt.1.1‖ ^ 2 := by unfold morseModel at hmod; linarith [sq_nonneg ‖pt.1.2‖]
  have hu_hi : ‖pt.1.1‖ ^ 2 ≤ 8 * D.ε p := by unfold morseModel at hmod; linarith [D.ε_pos p]
  have hdn := down_from_lower_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p
    hu_lo hu_hi hv_le hmod.le hzr
  have hF : F ((D.φ p).symm (prodEucIso 2 3 (pt.1.1, pt.1.2))) = v - D.ε p := F_rawAttachPt D p q
  dsimp only at hdn
  rw [hF] at hdn
  exact hdn

end RawHandleAndAvoidance5D

/-! ## Part 2 — Smooth Annular Belt Spheres `beltAnn`, `loTube`, `attach2Map`, and `loFlow` -/

section BeltSpheresAndExteriorFlow5D

/-- Auxiliary Euclidean product equivalence `Euc4 ≃L[ℝ] (Euc 2 × Euc 2)`. -/
private def euc4ProdCLETraj : Euc4 ≃L[ℝ] (Euc 2 × Euc 2) :=
  ({ toFun := euc4ToEuc2Prod
     invFun := euc2ProdToEuc4
     left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
     right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
     map_add' := fun a b => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
     map_smul' := fun c a => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) } :
    Euc4 ≃ₗ[ℝ] (Euc 2 × Euc 2)).toContinuousLinearEquiv

/-- **Complete Smooth Belt-Sphere, Attaching-Tube, and Exterior-Flow Data (`Morse2TrajectoriesData5D`)**:
Packages for a wall-trapped index-2 strip `(D, O)`:
- Radius-2 belt tubes `loTube p : closedBall 0 2 × unitSphere 3 → M_b` (continuous, injective,
  pairwise disjoint, locally finite),
- Genuine `AnnularCInfFramedSphere M_b ∅` belt spheres `beltAnn p` with **bijective `fderiv`** at
  every `θ : SphereS2` and `loTube p (w, θ) = (beltAnn p).extMap (θ.1, (1/2) • w.1)`!
- Attaching tubes `attach2Map p : ModelA2 → M_a` (continuous, injective, pairwise disjoint, locally finite),
- Exact global trajectory dichotomy outside `intBelt` / `intAttach`, and
- The exterior gradient-flow homeomorphism `loFlow` matching at every corner! -/
structure Morse2TrajectoriesData5D
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x)
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D) where
  loTube : CritInStrip5D F a b → (Metric.closedBall (0 : Euc 2) 2 × unitSphere 3) → {x : X // F x = b}
  loTube_val : ∀ p w θ, (loTube p (w, θ)).1 = O.Φ_ext (b - F (rawTubePt D p w θ)) (rawTubePt D p w θ)
  continuous_loTube : ∀ p, Continuous (loTube p)
  injective_loTube : ∀ p, Function.Injective (loTube p)
  disjoint_loTube : Pairwise (Disjoint on fun p => Set.range (loTube p))
  locallyFinite_loTube : LocallyFinite (fun p => Set.range (loTube p))
  beltAnn :
    let _ := regularLevelChartedSpace hF_sm hreg_b
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_b).1
    CritInStrip5D F a b → AnnularCInfFramedSphere {x : X // F x = b} ∅
  loTube_eq_beltAnn :
    let _ := regularLevelChartedSpace hF_sm hreg_b
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_b).1
    ∀ p (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      loTube p (w, θ) = (beltAnn p).extMap (θ.1, (1 / 2 : ℝ) • w.1)
  beltAnn_bijective_fderiv :
    let _ := regularLevelChartedSpace hF_sm hreg_b
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_b).1
    ∀ (p : CritInStrip5D F a b) (θ : SphereS2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((beltAnn p).core θ) ∘ annularLocalFramedMap4D (beltAnn p) θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))))
  attach2Map : CritInStrip5D F a b → ModelA2 → {x : X // F x = a}
  attach2Map_val : ∀ p q, (attach2Map p q).1 = O.Φ_ext (a - (v - D.ε p)) (rawAttachPt D p q)
  continuous_attach2Map : ∀ p, Continuous (attach2Map p)
  injective_attach2Map : ∀ p, Function.Injective (attach2Map p)
  disjoint_attach2Map : Pairwise (Disjoint on fun p => Set.range (attach2Map p))
  locallyFinite_attach2Map : LocallyFinite (fun p => Set.range (attach2Map p))
  -- Belt map restricted to `ModelBelt2` (via `modelH2ToDiskCap one_pos`):
  belt2Map : CritInStrip5D F a b → ModelBelt2 → {x : X // F x = b}
  belt2Map_eq_loTube : ∀ p (q : ModelBelt2),
    belt2Map p q = loTube p
      (⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1, by
        have h1 : ‖(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1‖ ≤ 1 :=
          mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.2
        rw [mem_closedBall_zero_iff]; linarith⟩,
       ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1,
        (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr q.2⟩)
  -- Global dichotomy: points outside `intBelt` / `intAttach` flow across `[a, b]` avoiding `clObsSet D`!
  avoid_down_not_intBelt : ∀ (y : {x : X // F x = b}),
    y ∉ (⋃ p, belt2Map p '' {q : ModelBelt2 | q.1 ∉ ModelA2}) →
    ∀ (N : ℕ), r_sm y.1 < slabCut (2 * N + 2) →
      (∀ τ ∈ Set.Icc (a - b) 0, O.Φ_N N τ y.1 ∉ clObsSet D) ∧
      (∀ τ ∈ Set.Icc (a - b) 0, ∀ p, O.Φ_N N τ y.1 ∈ rawHandle2 D p ↔
        ∃ (q : ModelBelt2) (_hA : q.1 ∈ ModelA2), y = belt2Map p q ∧ τ = (v - D.ε p) - b)
  avoid_up_not_intAttach : ∀ (x : {x : X // F x = a}),
    x ∉ (⋃ p, attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2}) →
    ∀ (N : ℕ), r_sm x.1 < slabCut (2 * N + 2) →
      (∀ τ ∈ Set.Icc 0 (b - a), O.Φ_N N τ x.1 ∉ clObsSet D) ∧
      (∀ τ ∈ Set.Icc 0 (b - a), ∀ p, O.Φ_N N τ x.1 ∈ rawHandle2 D p ↔
        ∃ (q : ModelA2) (_hB : q.1 ∈ ModelBelt2), x = attach2Map p q ∧ τ = (v - D.ε p) - a)
  loFlow :
    ((⋃ p, attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set {x : X // F x = a}) ≃ₜ
    ((⋃ p, belt2Map p '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set {x : X // F x = b})
  loFlow_val : ∀ x, (loFlow x).1.1 = O.Φ_ext (b - a) x.1.1
  loFlow_symm_val : ∀ y, (loFlow.symm y).1.1 = O.Φ_ext (a - b) y.1.1
  loFlow_corner : ∀ p (q : ModelA2) (hB : q.1 ∈ ModelBelt2)
    (hm : attach2Map p q ∈ (⋃ k, attach2Map k '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ),
    (loFlow ⟨attach2Map p q, hm⟩).1 = belt2Map p ⟨q.1, hB⟩

private lemma traj_hBp_lt_N
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut) (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) :
    ∀ p : CritInStrip5D F a b, ∀ z ∈ (D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p),
      r_sm z < slabCut (2 * D.slabOf p + 2) := fun p z hz =>
  lt_trans (wallFreeSlabOn_lt_slabCut hδ_pos (D.BR_sub_slab p hz)) (hslab_mono (by omega))

private lemma traj_loTube_mem
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    ∀ p (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      F (O.Φ_ext (b - F (rawTubePt D p w θ)) (rawTubePt D p w θ)) = b := by
  have hr_cont : Continuous r_sm := hr_sm.continuous
  have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
  intro p w θ
  let z₀ := rawTubePt D p w θ
  have hu₀ : ‖Real.sqrt (2 * D.ε p) • w.1‖ ^ 2 ≤ 16 * D.ε p := rawTubePt_u_sq_le_16 D p w θ
  have hv₀ : ‖Real.sqrt (D.ε p) • θ.1‖ ^ 2 = D.ε p := (rawTubePt_coord_norm_sq D p w θ).2.1
  have hzr : r_sm z₀ < slabCut (2 * D.slabOf p + 2) :=
    hBp_lt_N p z₀ ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
      (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w θ)), rfl⟩
  have hup := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p hu₀ hv₀ hzr
  have hFz0_ge : a ≤ F z₀ := (F_rawTubePt_mem_Icc D p w θ).1
  have hFz0_le : F z₀ ≤ b := (F_rawTubePt_mem_Icc D p w θ).2
  have hav' : ∀ τ ∈ Set.uIcc 0 (b - F z₀), O.Φ_N (D.slabOf p) τ z₀ ∉ obsSet D := fun τ hτ => by
    rw [Set.uIcc_of_le (by linarith)] at hτ
    exact fun h => hup.2.2.2.2.1 τ hτ (obsSet_subset_clObsSet D h)
  rw [O.Φ_ext_eq_N (D.slabOf p) z₀ (b - F z₀) hzr hFz0_ge hFz0_le (by linarith) (by linarith) hav'
    (b - F z₀) Set.right_mem_uIcc]
  have htr := O.trap_N (D.slabOf p) z₀ (b - F z₀) hzr hFz0_ge hFz0_le (by linarith) (by linarith) hav'
    (b - F z₀) Set.right_mem_uIcc
  linarith [htr.2.1]

private def traj_loTube
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    CritInStrip5D F a b → (Metric.closedBall (0 : Euc 2) 2 × unitSphere 3) → {x : X // F x = b} :=
  fun p q => ⟨O.Φ_ext (b - F (rawTubePt D p q.1 q.2)) (rawTubePt D p q.1 q.2),
    traj_loTube_mem hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O p q.1 q.2⟩

private def traj_loc5D
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) (q : Euc 3 × Euc 2) : X :=
  (D.φ p).symm (prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p)
    ((2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2)
    (Real.sqrt (D.ε p) • (annularRadialPullback q).1)))

private lemma traj_loc5D_in_ball
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) :
    ∀ p (q : Euc 3 × Euc 2), q ∈ annularSphereDomain →
      prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p)
        ((2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2)
        (Real.sqrt (D.ε p) • (annularRadialPullback q).1)) ∈ Metric.ball (0 : Euc5) (D.R p / 2) := by
  intro p q hq
  have hpull := annularRadialPullback_mem_target hq
  have hv1 : ‖(annularRadialPullback q).1‖ = 1 := mem_sphere_zero_iff_norm.mp hpull.1
  have hvε : ‖Real.sqrt (D.ε p) • (annularRadialPullback q).1‖ ^ 2 = D.ε p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (D.ε_pos p).le, hv1]; ring
  have hu16 : ‖(2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2‖ ^ 2 ≤ 16 * D.ε p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (by linarith [D.ε_pos p])]
    nlinarith [hpull.2, D.ε_pos p]
  have hle := norm_sq_morse23FlowToConstLevel_le
    (u₀ := (2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2)
    (D.ε_pos p) (mul_pos (by norm_num : (0 : ℝ) < 10) (D.ε_pos p)) hvε
  have hle' : ‖prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p)
      ((2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2)
      (Real.sqrt (D.ε p) • (annularRadialPullback q).1))‖ ^ 2 ≤ 14 * D.ε p := by
    have hratio : D.ε p / (10 * D.ε p) = 1 / 10 := by field_simp [(D.ε_pos p).ne']
    have hεp := D.ε_pos p
    rw [hratio] at hle
    have h2 : (2 : ℝ) * (1 / 10) = 1 / 5 := by norm_num
    rw [h2] at hle
    linarith
  rw [Metric.mem_ball, dist_zero_right]
  have hεR := D.ε_le_R p; have hRp := D.R_pos p
  nlinarith [norm_nonneg (prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p)
    ((2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2)
    (Real.sqrt (D.ε p) • (annularRadialPullback q).1)))]

private lemma traj_beltExt_F
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    ∀ p (q : Euc 3 × Euc 2), q ∈ annularSphereDomain →
      F (O.Φ_N (D.slabOf p) (b - (v + 10 * D.ε p)) (traj_loc5D D p q)) = b := by
  have hr_cont : Continuous r_sm := hr_sm.continuous
  have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
  let loc5D := traj_loc5D D
  intro p q hq
  have hpull := annularRadialPullback_mem_target hq
  have hv1 : ‖(annularRadialPullback q).1‖ = 1 := mem_sphere_zero_iff_norm.mp hpull.1
  have hvε : ‖Real.sqrt (D.ε p) • (annularRadialPullback q).1‖ ^ 2 = D.ε p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (D.ε_pos p).le, hv1]; ring
  have hu16 : ‖(2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2‖ ^ 2 ≤ 16 * D.ε p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (by linarith [D.ε_pos p])]
    nlinarith [hpull.2, D.ε_pos p]
  let u₀ := (2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2
  let v₀ := Real.sqrt (D.ε p) • (annularRadialPullback q).1
  let z₀ := (D.φ p).symm (prodEucIso 2 3 (u₀, v₀))
  have hy0_cbR : prodEucIso 2 3 (u₀, v₀) ∈ Metric.closedBall (0 : Euc5) (D.R p) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖prodEucIso 2 3 (u₀, v₀)‖ ^ 2 ≤ 17 * D.ε p := by rw [prodEucIso_norm_sq]; linarith
    nlinarith [D.ε_le_R p, D.R_pos p, norm_nonneg (prodEucIso 2 3 (u₀, v₀))]
  have hzr : r_sm z₀ < slabCut (2 * D.slabOf p + 2) := hBp_lt_N p z₀ ⟨_, hy0_cbR, rfl⟩
  have hup := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p hu16 hvε hzr
  have hFz0 : F z₀ = v - ‖u₀‖ ^ 2 + D.ε p := by
    change F ((D.φ p).symm (prodEucIso 2 3 (u₀, v₀))) = _
    rw [D.φ_quad p _ (D.cbR_sub_tgt p hy0_cbR), morseQuad_prodEucIso_23]; unfold morseModel; rw [hvε]; ring
  have hFz0_ge : a ≤ F z₀ := by
    have : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
    linarith
  have hFz0_le : F z₀ ≤ b := by
    have : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
    linarith [sq_nonneg ‖u₀‖]
  have hEq_loc : loc5D p q = O.Φ_N (D.slabOf p) ((v + 10 * D.ε p) - F z₀) z₀ := hup.2.2.2.1.symm
  change F (O.Φ_N (D.slabOf p) (b - (v + 10 * D.ε p)) (loc5D p q)) = b
  rw [hEq_loc, O.ΦN_add]
  have hsum_t : b - (v + 10 * D.ε p) + ((v + 10 * D.ε p) - F z₀) = b - F z₀ := by ring
  rw [hsum_t]
  have hav' : ∀ τ ∈ Set.uIcc 0 (b - F z₀), O.Φ_N (D.slabOf p) τ z₀ ∉ obsSet D := fun τ hτ => by
    rw [Set.uIcc_of_le (by linarith)] at hτ
    exact fun h => hup.2.2.2.2.1 τ hτ (obsSet_subset_clObsSet D h)
  have htr := O.trap_N (D.slabOf p) z₀ (b - F z₀) hzr hFz0_ge hFz0_le (by linarith) (by linarith) hav'
    (b - F z₀) Set.right_mem_uIcc
  linarith [htr.2.1]

private lemma traj_loTube_eq_ext
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    ∀ p (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      (traj_loTube hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O p (w, θ)).1 =
        O.Φ_N (D.slabOf p) (b - (v + 10 * D.ε p)) (traj_loc5D D p (θ.1, (1 / 2 : ℝ) • w.1)) := by
  have hr_cont : Continuous r_sm := hr_sm.continuous
  have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
  let loc5D := traj_loc5D D
  intro p w θ
  let z₀ := rawTubePt D p w θ
  have hu₀ : ‖Real.sqrt (2 * D.ε p) • w.1‖ ^ 2 ≤ 16 * D.ε p := rawTubePt_u_sq_le_16 D p w θ
  have hv₀ : ‖Real.sqrt (D.ε p) • θ.1‖ ^ 2 = D.ε p := (rawTubePt_coord_norm_sq D p w θ).2.1
  have hzr : r_sm z₀ < slabCut (2 * D.slabOf p + 2) :=
    hBp_lt_N p z₀ ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
      (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w θ)), rfl⟩
  have hup := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p hu₀ hv₀ hzr
  have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
  have hFz0_ge : a ≤ F z₀ := (F_rawTubePt_mem_Icc D p w θ).1
  have hFz0_le : F z₀ ≤ b := (F_rawTubePt_mem_Icc D p w θ).2
  have hav' : ∀ τ ∈ Set.uIcc 0 (b - F z₀), O.Φ_N (D.slabOf p) τ z₀ ∉ obsSet D := fun τ hτ => by
    rw [Set.uIcc_of_le (by linarith)] at hτ
    exact fun h => hup.2.2.2.2.1 τ hτ (obsSet_subset_clObsSet D h)
  have hpull_eq : annularRadialPullback (θ.1, (1 / 2 : ℝ) • w.1) = (θ.1, (1 / 2 : ℝ) • w.1) := by
    have hw_half : (1 / 2 : ℝ) • w.1 ∈ ClosedD2 := by
      rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
      norm_num; linarith
    exact annularRadialPullback_eq_self ⟨θ.1, θ.2⟩ ⟨(1 / 2 : ℝ) • w.1, hw_half⟩
  have hloc_eq : loc5D p (θ.1, (1 / 2 : ℝ) • w.1) =
      O.Φ_N (D.slabOf p) ((v + 10 * D.ε p) - F z₀) z₀ := by
    dsimp only [z₀, rawTubePt]
    rw [hup.2.2.2.1]
    dsimp only [loc5D, traj_loc5D]
    rw [hpull_eq]
    congr 3
    rw [smul_smul]; congr 1; ring
  change O.Φ_ext (b - F z₀) z₀ = O.Φ_N (D.slabOf p) (b - (v + 10 * D.ε p)) (loc5D p (θ.1, (1 / 2 : ℝ) • w.1))
  rw [O.Φ_ext_eq_N (D.slabOf p) z₀ (b - F z₀) hzr hFz0_ge hFz0_le (by linarith) (by linarith) hav'
    (b - F z₀) Set.right_mem_uIcc, hloc_eq, O.ΦN_add]
  have hsum : b - (v + 10 * D.ε p) + ((v + 10 * D.ε p) - F z₀) = b - F z₀ := by ring
  rw [hsum]

private lemma continuous_prodEuc_morse23Flow {ε c_hi : ℝ} (hε : 0 < ε) (hc : 0 < c_hi)
    {α : Type*} [TopologicalSpace α]
    {f₁ : α → Euc 2} {f₂ : α → Euc 3} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    Continuous (fun q => prodEucIso 2 3 (morse23FlowToConstLevel ε c_hi (f₁ q) (f₂ q))) := by
  have h1 : Continuous (fun q => (f₁ q, f₂ q)) := hf₁.prodMk hf₂
  generalize hg : (fun q => (f₁ q, f₂ q)) = g at h1
  have h2 : Continuous (fun q => prodEucIso 2 3 (morse23FlowToConstLevel ε c_hi (g q).1 (g q).2)) :=
    (prodEucIso 2 3).continuous.comp ((contDiff_morse23FlowToConstLevel hε hc).continuous.comp h1)
  refine h2.congr fun q => ?_
  have hgq : g q = (f₁ q, f₂ q) := congrFun hg.symm q
  rw [hgq]

private lemma contDiffOn_prodEuc_morse23Flow {ε c_hi : ℝ} (hε : 0 < ε) (hc : 0 < c_hi)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {f₁ : E → Euc 2} {f₂ : E → Euc 3} (hf₁ : ContDiffOn ℝ ∞ f₁ s) (hf₂ : ContDiffOn ℝ ∞ f₂ s) :
    ContDiffOn ℝ ∞ (fun q => prodEucIso 2 3 (morse23FlowToConstLevel ε c_hi (f₁ q) (f₂ q))) s := by
  have h1 : ContDiffOn ℝ ∞ (fun q => (f₁ q, f₂ q)) s := hf₁.prodMk hf₂
  generalize hg : (fun q => (f₁ q, f₂ q)) = g at h1
  have h2 : ContDiffOn ℝ ∞ (fun q => prodEucIso 2 3 (morse23FlowToConstLevel ε c_hi (g q).1 (g q).2)) s :=
    (prodEucIso 2 3).contDiff.comp_contDiffOn ((contDiff_morse23FlowToConstLevel hε hc).comp_contDiffOn h1)
  refine h2.congr fun q _ => ?_
  have hgq : g q = (f₁ q, f₂ q) := congrFun hg.symm q
  rw [hgq]

set_option maxHeartbeats 800000 in
private lemma traj_loTube_props
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    let loTube := traj_loTube hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
    (∀ p, Continuous (loTube p)) ∧
    (∀ p, Function.Injective (loTube p)) ∧
    Pairwise (Disjoint on fun p => Set.range (loTube p)) ∧
    LocallyFinite (fun p => Set.range (loTube p)) := by
  intro loTube
  have hr_cont : Continuous r_sm := hr_sm.continuous
  have hΦN_cont : ∀ N, Continuous (Function.uncurry (O.Φ_N N)) := fun N => (O.ΦN_sm N).continuous
  let M_b := {x : X // F x = b}
  have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
  let loc5D := traj_loc5D D
  have hloc5D_in_ball := traj_loc5D_in_ball D
  have hloTube_eq_ext := traj_loTube_eq_ext hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
  -- Continuity, injectivity, disjointness, and local finiteness of `loTube`:
  have hloTube_cont : ∀ p, Continuous (loTube p) := fun p => by
    refine Continuous.subtype_mk ?_ _
    have hloc_cont : Continuous (fun q : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3 =>
        loc5D p (q.2.1, (1 / 2 : ℝ) • q.1.1)) := by
      have hinner : Continuous (fun q : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3 =>
          prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p)
            ((2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback (q.2.1, (1 / 2 : ℝ) • q.1.1)).2)
            (Real.sqrt (D.ε p) • (annularRadialPullback (q.2.1, (1 / 2 : ℝ) • q.1.1)).1))) := by
        have hpull : Continuous (fun q : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3 =>
            annularRadialPullback (q.2.1, (1 / 2 : ℝ) • q.1.1)) :=
          contDiffOn_annularRadialPullback.continuousOn.comp_continuous
            ((continuous_subtype_val.comp continuous_snd).prodMk
              ((continuous_subtype_val.comp continuous_fst).const_smul (1 / 2 : ℝ)))
            (fun q => mem_annularSphereDomain_of_sphere ⟨q.2.1, q.2.2⟩ _)
        exact continuous_prodEuc_morse23Flow (D.ε_pos p) (mul_pos (by norm_num : (0 : ℝ) < 10) (D.ε_pos p))
          ((continuous_snd.comp hpull).const_smul (2 * Real.sqrt (2 * D.ε p)))
          ((continuous_fst.comp hpull).const_smul (Real.sqrt (D.ε p)))
      exact (D.φ p).continuousOn_symm.comp_continuous hinner fun q =>
        D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
          (Metric.ball_subset_closedBall (hloc5D_in_ball p (q.2.1, (1 / 2 : ℝ) • q.1.1)
            (mem_annularSphereDomain_of_sphere ⟨q.2.1, q.2.2⟩ _))))
    have hcomp : Continuous (fun q : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3 =>
        O.Φ_N (D.slabOf p) (b - (v + 10 * D.ε p)) (loc5D p (q.2.1, (1 / 2 : ℝ) • q.1.1))) :=
      (hΦN_cont (D.slabOf p)).comp (continuous_const.prodMk hloc_cont)
    exact hcomp.congr fun q => (hloTube_eq_ext p q.1 q.2).symm
  have hloTube_inj : ∀ p, Function.Injective (loTube p) := fun p ⟨w₁, θ₁⟩ ⟨w₂, θ₂⟩ hEq => by
    have hval := congrArg Subtype.val hEq
    rw [hloTube_eq_ext p w₁ θ₁, hloTube_eq_ext p w₂ θ₂] at hval
    have hinv := congrArg (O.Φ_N (D.slabOf p) (-(b - (v + 10 * D.ε p)))) hval
    simp only [O.ΦN_add, neg_add_cancel, O.ΦN_zero] at hinv
    have hm1 := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
      (Metric.ball_subset_closedBall (hloc5D_in_ball p (θ₁.1, (1 / 2 : ℝ) • w₁.1)
        (mem_annularSphereDomain_of_sphere ⟨θ₁.1, θ₁.2⟩ _))))
    have hm2 := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
      (Metric.ball_subset_closedBall (hloc5D_in_ball p (θ₂.1, (1 / 2 : ℝ) • w₂.1)
        (mem_annularSphereDomain_of_sphere ⟨θ₂.1, θ₂.2⟩ _))))
    have hφ := congrArg (D.φ p) hinv
    unfold traj_loc5D at hφ
    rw [(D.φ p).right_inv hm1, (D.φ p).right_inv hm2] at hφ
    have hflow := (prodEucIso 2 3).injective hφ
    have hp1 : annularRadialPullback (θ₁.1, (1 / 2 : ℝ) • w₁.1) = (θ₁.1, (1 / 2 : ℝ) • w₁.1) :=
      annularRadialPullback_eq_self ⟨θ₁.1, θ₁.2⟩ ⟨(1 / 2 : ℝ) • w₁.1, by
        rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]; norm_num
        linarith [mem_closedBall_zero_iff.mp w₁.2]⟩
    have hp2 : annularRadialPullback (θ₂.1, (1 / 2 : ℝ) • w₂.1) = (θ₂.1, (1 / 2 : ℝ) • w₂.1) :=
      annularRadialPullback_eq_self ⟨θ₂.1, θ₂.2⟩ ⟨(1 / 2 : ℝ) • w₂.1, by
        rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]; norm_num
        linarith [mem_closedBall_zero_iff.mp w₂.2]⟩
    rw [hp1, hp2] at hflow
    obtain ⟨hu_eq, hv_eq⟩ := morse23FlowToConstLevel_injective_on_sphere (D.ε_pos p) (by linarith [D.ε_pos p])
      (rawTubePt_coord_norm_sq D p w₁ θ₁).2.1 (rawTubePt_coord_norm_sq D p w₂ θ₂).2.1 hflow
    have hw_eq : w₁.1 = w₂.1 := by
      have h1 : Real.sqrt (2 * D.ε p) • w₁.1 = Real.sqrt (2 * D.ε p) • w₂.1 := by
        rw [smul_smul, smul_smul] at hu_eq
        rwa [show (2 : ℝ) * Real.sqrt (2 * D.ε p) * (1 / 2) = Real.sqrt (2 * D.ε p) by ring] at hu_eq
      exact smul_right_injective (Euc 2) (Real.sqrt_pos.mpr (by linarith [D.ε_pos p])).ne' h1
    have hθ_eq : θ₁.1 = θ₂.1 :=
      smul_right_injective (Euc 3) (Real.sqrt_pos.mpr (D.ε_pos p)).ne' hv_eq
    exact Prod.ext (Subtype.ext hw_eq) (Subtype.ext hθ_eq)
  have hloTube_disj : Pairwise (Disjoint on fun p => Set.range (loTube p)) := by
    intro p₁ p₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro y ⟨⟨w₁, θ₁⟩, hy₁⟩ ⟨⟨w₂, θ₂⟩, hy₂⟩
    suffices haux : ∀ (p₁ p₂ : CritInStrip5D F a b) (w₁ w₂ : Metric.closedBall (0 : Euc 2) 2)
        (θ₁ θ₂ : unitSphere 3), p₁ ≠ p₂ → loTube p₁ (w₁, θ₁) = y → loTube p₂ (w₂, θ₂) = y →
        F (rawTubePt D p₁ w₁ θ₁) ≤ F (rawTubePt D p₂ w₂ θ₂) → False by
      rcases le_total (F (rawTubePt D p₁ w₁ θ₁)) (F (rawTubePt D p₂ w₂ θ₂)) with hle | hle
      · exact haux p₁ p₂ w₁ w₂ θ₁ θ₂ hne hy₁ hy₂ hle
      · exact haux p₂ p₁ w₂ w₁ θ₂ θ₁ hne.symm hy₂ hy₁ hle
    clear p₁ p₂ w₁ θ₁ w₂ θ₂ hne hy₁ hy₂
    intro p₁ p₂ w₁ w₂ θ₁ θ₂ hne hy₁ hy₂ hle
    let z₁ := rawTubePt D p₁ w₁ θ₁
    let z₂ := rawTubePt D p₂ w₂ θ₂
    let N : ℕ := max (D.slabOf p₁) (D.slabOf p₂) + 1
    have hzr1 : r_sm z₁ < slabCut (2 * N + 2) :=
      lt_trans (hBp_lt_N p₁ z₁ ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p₁])
        (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p₁ w₁ θ₁)), rfl⟩) (hslab_mono (by omega))
    have hzr2 : r_sm z₂ < slabCut (2 * N + 2) :=
      lt_trans (hBp_lt_N p₂ z₂ ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p₂])
        (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p₂ w₂ θ₂)), rfl⟩) (hslab_mono (by omega))
    have hu1 : ‖Real.sqrt (2 * D.ε p₁) • w₁.1‖ ^ 2 ≤ 16 * D.ε p₁ := rawTubePt_u_sq_le_16 D p₁ w₁ θ₁
    have hu2 : ‖Real.sqrt (2 * D.ε p₂) • w₂.1‖ ^ 2 ≤ 16 * D.ε p₂ := rawTubePt_u_sq_le_16 D p₂ w₂ θ₂
    have hup1 := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p₁ hu1
      (rawTubePt_coord_norm_sq D p₁ w₁ θ₁).2.1 hzr1
    have hup2 := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p₂ hu2
      (rawTubePt_coord_norm_sq D p₂ w₂ θ₂).2.1 hzr2
    have hF1_ge : a ≤ F z₁ := (F_rawTubePt_mem_Icc D p₁ w₁ θ₁).1
    have hF1_le : F z₁ ≤ b := (F_rawTubePt_mem_Icc D p₁ w₁ θ₁).2
    have hF2_ge : a ≤ F z₂ := (F_rawTubePt_mem_Icc D p₂ w₂ θ₂).1
    have hF2_le : F z₂ ≤ b := (F_rawTubePt_mem_Icc D p₂ w₂ θ₂).2
    have hav1 : ∀ τ ∈ Set.uIcc 0 (b - F z₁), O.Φ_N N τ z₁ ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_le (by linarith)] at hτ; exact fun h => hup1.2.2.2.2.1 τ hτ (obsSet_subset_clObsSet D h)
    have hav2 : ∀ τ ∈ Set.uIcc 0 (b - F z₂), O.Φ_N N τ z₂ ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_le (by linarith)] at hτ; exact fun h => hup2.2.2.2.2.1 τ hτ (obsSet_subset_clObsSet D h)
    have hEq_y : O.Φ_N N (b - F z₁) z₁ = O.Φ_N N (b - F z₂) z₂ := by
      have hy := congrArg Subtype.val (hy₁.trans hy₂.symm)
      change O.Φ_ext (b - F z₁) z₁ = O.Φ_ext (b - F z₂) z₂ at hy
      rw [O.Φ_ext_eq_N N z₁ (b - F z₁) hzr1 hF1_ge hF1_le (by linarith) (by linarith) hav1 (b - F z₁) Set.right_mem_uIcc,
        O.Φ_ext_eq_N N z₂ (b - F z₂) hzr2 hF2_ge hF2_le (by linarith) (by linarith) hav2 (b - F z₂) Set.right_mem_uIcc] at hy
      exact hy
    have hhit : O.Φ_N N (F z₂ - F z₁) z₁ = z₂ := by
      have h := congrArg (O.Φ_N N (-(b - F z₂))) hEq_y
      simp only [O.ΦN_add, neg_add_cancel, O.ΦN_zero] at h
      have hsub : -(b - F z₂) + (b - F z₁) = F z₂ - F z₁ := by ring
      rwa [hsub] at h
    exact hup1.2.2.2.2.2 (F z₂ - F z₁) ⟨by linarith, by change F z₂ - F z₁ ≤ b - F z₁; linarith⟩ p₂ hne.symm
      (Real.sqrt (2 * D.ε p₂) • w₂.1) (Real.sqrt (D.ε p₂) • θ₂.1) hu2
      (rawTubePt_coord_norm_sq D p₂ w₂ θ₂).2.1.le hhit
  have hloTube_lf : LocallyFinite (fun p => Set.range (loTube p)) := by
    intro y
    obtain ⟨N, hN⟩ := hslab_unbdd y.1
    refine ⟨{z : M_b | r_sm z.1 < slabCut (2 * N + 2)},
      (isOpen_lt (hr_cont.comp continuous_subtype_val) continuous_const).mem_nhds hN, ?_⟩
    refine (D.slabOf_fin (2 * N + 4)).subset ?_
    rintro p ⟨y', ⟨⟨w, θ⟩, hy'⟩, hy'r⟩
    by_contra hgt
    have hgt' : 2 * N + 4 < D.slabOf p := Nat.lt_of_not_ge hgt
    -- `y'` is reached from `z₀ ∈ wallFreeSlabOn (D.slabOf p)` by `O.Φ_N (D.slabOf p)` avoiding `obsSet D`,
    -- so `r_sm y' > slabCut (D.slabOf p - 2) ≥ slabCut (2 * N + 2)`!
    let z₀ := rawTubePt D p w θ
    have hu₀ : ‖Real.sqrt (2 * D.ε p) • w.1‖ ^ 2 ≤ 16 * D.ε p := rawTubePt_u_sq_le_16 D p w θ
    have hzr : r_sm z₀ < slabCut (2 * D.slabOf p + 2) :=
      hBp_lt_N p z₀ ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
        (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w θ)), rfl⟩
    have hup := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p hu₀
      (rawTubePt_coord_norm_sq D p w θ).2.1 hzr
    have hFz0_ge : a ≤ F z₀ := (F_rawTubePt_mem_Icc D p w θ).1
    have hFz0_le : F z₀ ≤ b := (F_rawTubePt_mem_Icc D p w θ).2
    have hav : ∀ τ ∈ Set.uIcc 0 (b - F z₀), O.Φ_N (D.slabOf p) τ z₀ ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_le (by linarith)] at hτ; exact fun h => hup.2.2.2.2.1 τ hτ (obsSet_subset_clObsSet D h)
    -- Flow backward from `y'` using `O.Φ_N N` vs forward from `z₀`: `r_sm y' < slabCut (2*N+2)` forces
    -- `r_sm (O.Φ_N N (F z₀ - b) y') < slabCut (2*N+3)` AND `O.Φ_N N (F z₀ - b) y' = z₀`, impossible since `z₀ ∈ wallFreeSlabOn (D.slabOf p)`!
    have hy'_eq : O.Φ_N (D.slabOf p) (b - F z₀) z₀ = y'.1 := by
      have h1 := congrArg Subtype.val hy'
      change O.Φ_ext (b - F z₀) z₀ = y'.1 at h1
      rwa [O.Φ_ext_eq_N (D.slabOf p) z₀ (b - F z₀) hzr hFz0_ge hFz0_le (by linarith) (by linarith) hav
        (b - F z₀) Set.right_mem_uIcc] at h1
    have hrev_avoid : ∀ s ∈ Set.uIcc 0 (F z₀ - b), O.Φ_N (D.slabOf p) s y'.1 ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge (by linarith)] at hs
      rw [← hy'_eq, O.ΦN_add]
      exact hav (s + (b - F z₀)) (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hy'r_big : r_sm y'.1 < slabCut (2 * D.slabOf p + 2) := lt_trans hy'r (hslab_mono (by omega))
    have hagree := O.agree_N (D.slabOf p) N y'.1 (F z₀ - b) hy'r_big hy'r
      (by rw [y'.2]; linarith) (by rw [y'.2]) (by rw [y'.2]; linarith) (by rw [y'.2]; linarith) hrev_avoid
    have hrev_avoidN : ∀ s ∈ Set.uIcc 0 (F z₀ - b), O.Φ_N N s y'.1 ∉ obsSet D := fun s hs => by
      rw [← hagree s hs]; exact hrev_avoid s hs
    have htrN := O.trap_N N y'.1 (F z₀ - b) hy'r (by rw [y'.2]; linarith) (by rw [y'.2])
      (by rw [y'.2]; linarith) (by rw [y'.2]; linarith) hrev_avoidN (F z₀ - b) Set.right_mem_uIcc
    have hz0_eq : O.Φ_N N (F z₀ - b) y'.1 = z₀ := by
      rw [← hagree (F z₀ - b) Set.right_mem_uIcc, ← hy'_eq, O.ΦN_add, show F z₀ - b + (b - F z₀) = 0 by ring, O.ΦN_zero]
    rw [hz0_eq] at htrN
    have hz0_slab := D.BR_sub_slab p ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
      (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w θ)), rfl⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : D.slabOf p ≠ 0) with ⟨mp, hmp⟩
    rw [hmp] at hz0_slab
    have h1 : slabCut mp < r_sm z₀ := wallFreeSlabOn_gt_slabCut hδ_pos hz0_slab
    have h2 : slabCut (2 * N + 3) ≤ slabCut mp := hslab_mono.monotone (by omega)
    linarith [htrN.1]
  exact ⟨hloTube_cont, hloTube_inj, hloTube_disj, hloTube_lf⟩

set_option maxHeartbeats 800000 in
private def traj_buildBeltAnn
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    (hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    let _ := regularLevelChartedSpace hF_sm hreg_b
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_b).1
    ∀ p : CritInStrip5D F a b,
      { g : AnnularCInfFramedSphere {x : X // F x = b} ∅ //
        (∀ (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
          traj_loTube hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O p (w, θ) =
            g.extMap (θ.1, (1 / 2 : ℝ) • w.1)) ∧
        (∀ θ : SphereS2, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (g.core θ) ∘ annularLocalFramedMap4D g θ)
            (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))))) } := by
    classical
    intro _ _ p
    let M_b := {x : X // F x = b}
    let loTube := traj_loTube hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
    let loc5D := traj_loc5D D
    have hloc5D_in_ball := traj_loc5D_in_ball D
    have hbeltExt_F := traj_beltExt_F hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
    have hloTube_eq_ext := traj_loTube_eq_ext hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
    have hloTube_inj := (traj_loTube_props hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O).2.1
    let t_up : ℝ := b - (v + 10 * D.ε p)
    let Np : ℕ := D.slabOf p
    let basePt : M_b := loTube p (⟨0, mem_closedBall_self (by norm_num)⟩, northPoleU3)
    let extMap : Euc 3 × Euc 2 → M_b := fun q =>
      if hq : q ∈ annularSphereDomain then
        ⟨O.Φ_N Np t_up (loc5D p q), hbeltExt_F p q hq⟩
      else basePt
    have hloc5D_sm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc5)) ∞ (loc5D p) annularSphereDomain := by
      have hinner : ContDiffOn ℝ ∞ (fun q : Euc 3 × Euc 2 =>
          prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p)
            ((2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2)
            (Real.sqrt (D.ε p) • (annularRadialPullback q).1))) annularSphereDomain := by
        exact contDiffOn_prodEuc_morse23Flow (D.ε_pos p) (mul_pos (by norm_num : (0 : ℝ) < 10) (D.ε_pos p))
          ((contDiff_snd.comp_contDiffOn contDiffOn_annularRadialPullback).const_smul _)
          ((contDiff_fst.comp_contDiffOn contDiffOn_annularRadialPullback).const_smul _)
      exact (D.φ_symm_sm p).comp hinner.contMDiffOn fun q hq =>
        D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
          (Metric.ball_subset_closedBall (hloc5D_in_ball p q hq)))
    have hext_sm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extMap annularSphereDomain := by
      intro q hq
      have h5_at : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc5)) ∞ (fun r => (extMap r).1) q := by
        have hev : (fun r => (extMap r).1) =ᶠ[𝓝 q] fun r => O.Φ_N Np t_up (loc5D p r) := by
          filter_upwards [isOpen_annularSphereDomain.mem_nhds hq] with r hr
          simp only [extMap, hr, ↓reduceDIte]
        have hloc_at : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc5)) ∞
            (fun r => O.Φ_N Np t_up (loc5D p r)) q := by
          have hpair : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) ∞
              (fun r => (t_up, loc5D p r)) q :=
            contMDiffAt_const.prodMk (hloc5D_sm.contMDiffAt (isOpen_annularSphereDomain.mem_nhds hq))
          exact ContMDiffAt.comp (g := Function.uncurry (O.Φ_N Np)) (f := fun r => (t_up, loc5D p r))
            q ((O.ΦN_sm Np) (t_up, loc5D p q)) hpair
        exact hloc_at.congr_of_eventuallyEq hev
      have h5_euc5 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞
          (fun z : Euc5 => (extMap ((prodEucIso 3 2).symm z)).1) (prodEucIso 3 2 q) := by
        have hsymm : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc 3 × Euc 2)) ∞
            (fun z : Euc5 => (prodEucIso 3 2).symm z) (prodEucIso 3 2 q) :=
          (prodEucIso 3 2).symm.contDiff.contMDiff.contMDiffAt
        have h5' : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc5)) ∞
            (fun r => (extMap r).1) ((prodEucIso 3 2).symm (prodEucIso 3 2 q)) := by
          rwa [(prodEucIso 3 2).symm_apply_apply]
        exact h5'.comp (prodEucIso 3 2 q) hsymm
      have h4_euc5 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) ∞
          (fun z : Euc5 => extMap ((prodEucIso 3 2).symm z)) (prodEucIso 3 2 q) :=
        contMDiffAt_regularLevel_subtype_mk hF_sm hreg_b h5_euc5
      have h4_prod : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
          (fun r => extMap ((prodEucIso 3 2).symm (prodEucIso 3 2 r))) q :=
        h4_euc5.comp q (prodEucIso 3 2).contDiff.contMDiff.contMDiffAt
      exact (h4_prod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
        dsimp only; rw [(prodEucIso 3 2).symm_apply_apply])).contMDiffWithinAt
    have hext_eq_loTube : ∀ (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
        loTube p (w, θ) = extMap (θ.1, (1 / 2 : ℝ) • w.1) := fun w θ => by
      apply Subtype.ext
      have hmem : (θ.1, (1 / 2 : ℝ) • w.1) ∈ annularSphereDomain :=
        mem_annularSphereDomain_of_sphere ⟨θ.1, θ.2⟩ _
      simp only [extMap, hmem, ↓reduceDIte]
      exact hloTube_eq_ext p w θ
    let framingFun : (SphereS2 × ClosedD2) → M_b := fun q => extMap (q.1.1, q.2.1)
    have hframing_cont : Continuous framingFun :=
      hext_sm.continuousOn.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
        (fun q => mem_annularSphereDomain_of_sphere q.1 q.2.1)
    have hframing_inj : Function.Injective framingFun := fun ⟨θ₁, v₁⟩ ⟨θ₂, v₂⟩ hEq => by
      have hw₁ : (2 : ℝ) • v₁.1 ∈ Metric.closedBall (0 : Euc 2) 2 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]; norm_num
        linarith [mem_closedBall_zero_iff.mp v₁.2]
      have hw₂ : (2 : ℝ) • v₂.1 ∈ Metric.closedBall (0 : Euc 2) 2 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]; norm_num
        linarith [mem_closedBall_zero_iff.mp v₂.2]
      have h1 : (1 / 2 : ℝ) • ((2 : ℝ) • v₁.1) = v₁.1 := by rw [smul_smul]; norm_num
      have h2 : (1 / 2 : ℝ) • ((2 : ℝ) • v₂.1) = v₂.1 := by rw [smul_smul]; norm_num
      have hlt : loTube p (⟨(2 : ℝ) • v₁.1, hw₁⟩, ⟨θ₁.1, θ₁.2⟩) =
          loTube p (⟨(2 : ℝ) • v₂.1, hw₂⟩, ⟨θ₂.1, θ₂.2⟩) := by
        rw [hext_eq_loTube, hext_eq_loTube, h1, h2]; exact hEq
      have hp := hloTube_inj p hlt
      have hv_eq : v₁.1 = v₂.1 :=
        smul_right_injective (Euc 2) (by norm_num : (2 : ℝ) ≠ 0) (congrArg Subtype.val (congrArg Prod.fst hp))
      have hθ_eq : θ₁.1 = θ₂.1 := congrArg Subtype.val (congrArg Prod.snd hp)
      exact Prod.ext (Subtype.ext hθ_eq) (Subtype.ext hv_eq)
    let g : AnnularCInfFramedSphere M_b ∅ :=
      { framing := ⟨framingFun, hframing_cont⟩
        disjoint_K := Set.disjoint_empty _
        locally_injective := fun _ => ⟨Set.univ, isOpen_univ.mem_nhds trivial, fun _ _ _ _ h => hframing_inj h⟩
        extMap := extMap
        contMDiffOn_extMap := hext_sm
        extMap_eq := fun _ _ => rfl }
    refine ⟨g, hext_eq_loTube, ?_⟩
    -- Bijectivity of `fderiv` at every `θ : SphereS2` via injectivity into `Euc5` + `fderiv_morse23FlowToConstLevel_injective_at_core`!
    intro θ
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))
    let q₀ : M_b := g.core θ
    let e4 := chartAt Euc4 q₀
    have hpt : annularLocalFramedMap4D g θ z₀ = q₀ := by
      simp only [annularLocalFramedMap4D, z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact annularLocalCoreMap4D_apply_coord g θ
    have hinj : Function.Injective (fderiv ℝ (e4 ∘ annularLocalFramedMap4D g θ) z₀) := by
      -- Compose on the left with `D.φ p ∘ O.Φ_N Np (-t_up) ∘ Subtype.val ∘ e4.symm`!
      let ψ : Euc4 → Euc5 := fun u => D.φ p (O.Φ_N Np (-t_up) (e4.symm u).1)
      have hval_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (Subtype.val : M_b → X) :=
        (regular_level_is_smooth_4manifold hF_sm hreg_b).2
      have hq₀_loc : O.Φ_N Np (-t_up) q₀.1 = loc5D p (θ.1, (0 : Euc 2)) := by
        have h1 : q₀.1 = O.Φ_N Np t_up (loc5D p (θ.1, (0 : Euc 2))) := by
          change (extMap (θ.1, (0 : Euc 2))).1 = _
          have hm : (θ.1, (0 : Euc 2)) ∈ annularSphereDomain := mem_annularSphereDomain_of_sphere θ 0
          simp only [extMap, hm, ↓reduceDIte]
        rw [h1, O.ΦN_add, neg_add_cancel, O.ΦN_zero]
      have hloc0_src : loc5D p (θ.1, (0 : Euc 2)) ∈ (D.φ p).source :=
        (D.φ p).map_target (D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
          (Metric.ball_subset_closedBall (hloc5D_in_ball p (θ.1, 0) (mem_annularSphereDomain_of_sphere θ 0)))))
      have hψ_cd : ContDiffAt ℝ ∞ ψ (e4 q₀) := by
        have he4_max : e4 ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M_b :=
          IsManifold.chart_mem_maximalAtlas q₀
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e4.symm (e4 q₀) :=
          (contMDiffOn_symm_of_mem_maximalAtlas he4_max).contMDiffAt
            (e4.open_target.mem_nhds (e4.map_source (mem_chart_source Euc4 q₀)))
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (fun u => (e4.symm u).1) (e4 q₀) :=
          (hval_sm (e4.symm (e4 q₀))).comp (e4 q₀) h1
        have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (fun u => O.Φ_N Np (-t_up) (e4.symm u).1) (e4 q₀) := by
          have hpair : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) ∞
              (fun u => (-t_up, (e4.symm u).1)) (e4 q₀) := contMDiffAt_const.prodMk h2
          exact ContMDiffAt.comp (g := Function.uncurry (O.Φ_N Np)) (f := fun u => (-t_up, (e4.symm u).1))
            (e4 q₀) ((O.ΦN_sm Np) (-t_up, (e4.symm (e4 q₀)).1)) hpair
        have hmem_src : O.Φ_N Np (-t_up) (e4.symm (e4 q₀)).1 ∈ (D.φ p).source := by
          rw [e4.left_inv (mem_chart_source Euc4 q₀), hq₀_loc]; exact hloc0_src
        have h4 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ ψ (e4 q₀) :=
          ((D.φ_sm p).contMDiffAt ((D.φ p).open_source.mem_nhds hmem_src)).comp (e4 q₀) h3
        exact contMDiffAt_iff_contDiffAt.mp h4
      let F_euc : Euc4 → Euc5 := fun z =>
        prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p)
          ((2 * Real.sqrt (2 * D.ε p)) • (euc4ToEuc2Prod z).2)
          (Real.sqrt (D.ε p) • sphereLocalParam4D θ (euc4ToEuc2Prod z).1))
      have hev_comp : (ψ ∘ (e4 ∘ annularLocalFramedMap4D g θ)) =ᶠ[𝓝 z₀] F_euc := by
        have hcontG := (contMDiff_annularLocalFramedMap4D g θ).continuous.continuousAt (x := z₀)
        have hmem_e4 : ∀ᶠ z in 𝓝 z₀, annularLocalFramedMap4D g θ z ∈ e4.source :=
          hcontG.eventually (e4.open_source.mem_nhds (hpt.symm ▸ mem_chart_source Euc4 q₀))
        have hsmall_w : ∀ᶠ z in 𝓝 z₀, ‖(euc4ToEuc2Prod z).2‖ < 1 := by
          have hc : Continuous (fun z : Euc4 => ‖(euc4ToEuc2Prod z).2‖) :=
            continuous_norm.comp (continuous_snd.comp euc4ProdCLETraj.continuous)
          exact hc.continuousAt.eventually (isOpen_Iio.mem_nhds (by
            change ‖(euc4ToEuc2Prod z₀).2‖ < 1
            simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]))
        filter_upwards [hmem_e4, hsmall_w] with z hz_src hz_w
        change D.φ p (O.Φ_N Np (-t_up) (e4.symm (e4 (annularLocalFramedMap4D g θ z))).1) = F_euc z
        rw [e4.left_inv hz_src]
        have hdom : (sphereLocalParam4D θ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) ∈ annularSphereDomain :=
          mem_annularSphereDomain_of_sphere ⟨sphereLocalParam4D θ _, sphereLocalParam4D_mem_sphere θ _⟩ _
        change D.φ p (O.Φ_N Np (-t_up) (extMap (sphereLocalParam4D θ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)).1) = F_euc z
        simp only [extMap, hdom, ↓reduceDIte, O.ΦN_add, neg_add_cancel, O.ΦN_zero]
        have hpull : annularRadialPullback (sphereLocalParam4D θ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) =
            (sphereLocalParam4D θ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) :=
          annularRadialPullback_eq_self ⟨sphereLocalParam4D θ _, sphereLocalParam4D_mem_sphere θ _⟩
            ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz_w.le⟩
        have hloc_tgt := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
          (Metric.ball_subset_closedBall (hloc5D_in_ball p _ hdom)))
        dsimp only [loc5D, traj_loc5D]
        rw [(D.φ p).right_inv hloc_tgt, hpull]
      have hfd_comp := fderiv_comp z₀
        (by change DifferentiableAt ℝ ψ (e4 (annularLocalFramedMap4D g θ z₀)); rw [hpt]; exact hψ_cd.differentiableAt (by simp))
        ((contDiffAt_chart_annularLocalFramedMap4D g θ).differentiableAt (by simp))
      rw [hev_comp.fderiv_eq] at hfd_comp
      have hFeuc_inj : Function.Injective (fderiv ℝ F_euc z₀) :=
        fderiv_morse23FlowToConstLevel_injective_at_core (D.ε_pos p)
          (mul_pos (by norm_num : (0 : ℝ) < 10) (D.ε_pos p))
          (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos two_pos (D.ε_pos p)))) θ
      intro u₁ u₂ hEq
      apply hFeuc_inj
      rw [hfd_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hEq]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma traj_attach2Map_mem
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    ∀ p (q : ModelA2),
      F (O.Φ_ext (a - (v - D.ε p)) (rawAttachPt D p q)) = a := by
  have hr_cont : Continuous r_sm := hr_sm.continuous
  have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
  intro p q
  let pt := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩
  let z₀ := rawAttachPt D p q
  have hmod : morseModel 2 3 pt.1 = -D.ε p := by
    have h := (stdHandle23HomeoModelH2Cap_attach (D.ε_pos p) pt).mp
    rw [(stdHandle23HomeoModelH2Cap (D.ε_pos p)).apply_symm_apply] at h; exact h q.2
  have hv_le : ‖pt.1.2‖ ^ 2 ≤ D.ε p := pt.2.2
  have hu_lo : D.ε p ≤ ‖pt.1.1‖ ^ 2 := by unfold morseModel at hmod; linarith [sq_nonneg ‖pt.1.2‖]
  have hu_hi : ‖pt.1.1‖ ^ 2 ≤ 8 * D.ε p := by unfold morseModel at hmod; linarith [D.ε_pos p]
  have hzr : r_sm z₀ < slabCut (2 * D.slabOf p + 2) := by
    rcases rawHandle2_sub_halfBall D p ⟨_, ⟨pt.1, pt.2, rfl⟩, rfl⟩ with ⟨y, hy, hyEq⟩
    exact hBp_lt_N p z₀ ⟨y, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hy), hyEq⟩
  have hdn := down_from_lower_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p
    hu_lo hu_hi hv_le hmod.le hzr
  have hFz0 : F z₀ = v - D.ε p := F_rawAttachPt D p q
  have hFz0_ge : a ≤ F z₀ := by
    have : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
    linarith
  have hFz0_le : F z₀ ≤ b := by linarith [D.ε_pos p]
  have hav' : ∀ τ ∈ Set.uIcc 0 (a - (v - D.ε p)), O.Φ_N (D.slabOf p) τ z₀ ∉ obsSet D := fun τ hτ => by
    rw [Set.uIcc_of_ge (by linarith)] at hτ
    have hτ' : τ ∈ Set.Icc (a - F z₀) 0 := by rwa [hFz0]
    exact fun h => hdn.2.1 τ hτ' (obsSet_subset_clObsSet D h)
  rw [O.Φ_ext_eq_N (D.slabOf p) z₀ (a - (v - D.ε p)) hzr hFz0_ge hFz0_le (by linarith) (by linarith) hav'
    (a - (v - D.ε p)) Set.right_mem_uIcc]
  have htr := O.trap_N (D.slabOf p) z₀ (a - (v - D.ε p)) hzr hFz0_ge hFz0_le (by linarith) (by linarith) hav'
    (a - (v - D.ε p)) Set.right_mem_uIcc
  linarith [htr.2.1]

private def traj_attach2Map
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    CritInStrip5D F a b → ModelA2 → {x : X // F x = a} :=
  fun p q => ⟨O.Φ_ext (a - (v - D.ε p)) (rawAttachPt D p q),
    traj_attach2Map_mem hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O p q⟩

set_option maxHeartbeats 800000 in
private lemma traj_attach2Map_props
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    let attach2Map := traj_attach2Map hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
    (∀ p, Continuous (attach2Map p)) ∧
    (∀ p, Function.Injective (attach2Map p)) ∧
    Pairwise (Disjoint on fun p => Set.range (attach2Map p)) ∧
    LocallyFinite (fun p => Set.range (attach2Map p)) := by
  intro attach2Map
  have hr_cont : Continuous r_sm := hr_sm.continuous
  have hΦN_cont : ∀ N, Continuous (Function.uncurry (O.Φ_N N)) := fun N => (O.ΦN_sm N).continuous
  let M_a := {x : X // F x = a}
  have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
  have hattach_eq_N : ∀ p (q : ModelA2),
      (attach2Map p q).1 = O.Φ_N (D.slabOf p) (a - (v - D.ε p)) (rawAttachPt D p q) := by
    intro p q
    let pt := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩
    let z₀ := rawAttachPt D p q
    have hzr : r_sm z₀ < slabCut (2 * D.slabOf p + 2) := by
      rcases rawHandle2_sub_halfBall D p ⟨_, ⟨pt.1, pt.2, rfl⟩, rfl⟩ with ⟨y, hy, hyEq⟩
      exact hBp_lt_N p z₀ ⟨y, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hy), hyEq⟩
    have hdn := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzr
    have hFz0 : F z₀ = v - D.ε p := F_rawAttachPt D p q
    have hFz0_ge : a ≤ F z₀ := by
      have : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
      linarith
    have hav' : ∀ τ ∈ Set.uIcc 0 (a - (v - D.ε p)), O.Φ_N (D.slabOf p) τ z₀ ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_ge (by linarith)] at hτ
      exact fun h => hdn.2.1 τ hτ (obsSet_subset_clObsSet D h)
    exact O.Φ_ext_eq_N (D.slabOf p) z₀ (a - (v - D.ε p)) hzr hFz0_ge (by linarith [D.ε_pos p])
      (by linarith) (by linarith) hav' (a - (v - D.ε p)) Set.right_mem_uIcc
  have hattach_cont : ∀ p, Continuous (attach2Map p) := fun p => by
    refine Continuous.subtype_mk ?_ _
    have hraw_cont : Continuous (rawAttachPt D p) := by
      have h1 : Continuous (fun q : ModelA2 =>
          prodEucIso 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).1) :=
        (prodEucIso 2 3).continuous.comp (continuous_subtype_val.comp
          ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm.continuous.comp
            (Continuous.subtype_mk continuous_subtype_val _)))
      exact (D.φ p).continuousOn_symm.comp_continuous h1 fun q => by
        have hsq := stdHandle23_norm_sq_le (D.ε_pos p) ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).2
        exact D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by
          rw [dist_zero_right]; nlinarith [D.ε_le_R p, D.R_pos p, norm_nonneg (prodEucIso 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).1)]))
    exact ((hΦN_cont (D.slabOf p)).comp (continuous_const.prodMk hraw_cont)).congr fun q =>
      (hattach_eq_N p q).symm
  have hattach_inj : ∀ p, Function.Injective (attach2Map p) := fun p q₁ q₂ hEq => by
    have hval := congrArg Subtype.val hEq
    rw [hattach_eq_N p q₁, hattach_eq_N p q₂] at hval
    have hinv := congrArg (O.Φ_N (D.slabOf p) (-(a - (v - D.ε p)))) hval
    simp only [O.ΦN_add, neg_add_cancel, O.ΦN_zero] at hinv
    have h1 := D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      have := stdHandle23_norm_sq_le (D.ε_pos p) ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q₁.1, q₁.2.1⟩).2
      nlinarith [D.ε_le_R p, D.R_pos p, norm_nonneg (prodEucIso 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q₁.1, q₁.2.1⟩).1)]))
    have h2 := D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      have := stdHandle23_norm_sq_le (D.ε_pos p) ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q₂.1, q₂.2.1⟩).2
      nlinarith [D.ε_le_R p, D.R_pos p, norm_nonneg (prodEucIso 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q₂.1, q₂.2.1⟩).1)]))
    have hφ := congrArg (D.φ p) hinv
    unfold rawAttachPt at hφ
    rw [(D.φ p).right_inv h1, (D.φ p).right_inv h2] at hφ
    have hpt := Subtype.ext ((prodEucIso 2 3).injective hφ)
    have hH := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm.injective hpt
    exact Subtype.ext (congrArg (Subtype.val : ModelH2 → _) hH)
  have hattach_disj : Pairwise (Disjoint on fun p => Set.range (attach2Map p)) := by
    intro p₁ p₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro x ⟨q₁, hx₁⟩ ⟨q₂, hx₂⟩
    suffices haux : ∀ (p₁ p₂ : CritInStrip5D F a b) (q₁ q₂ : ModelA2),
        p₁ ≠ p₂ → attach2Map p₁ q₁ = x → attach2Map p₂ q₂ = x → D.ε p₁ ≤ D.ε p₂ → False by
      rcases le_total (D.ε p₁) (D.ε p₂) with hle | hle
      · exact haux p₁ p₂ q₁ q₂ hne hx₁ hx₂ hle
      · exact haux p₂ p₁ q₂ q₁ hne.symm hx₂ hx₁ hle
    clear p₁ p₂ q₁ q₂ hne hx₁ hx₂
    intro p₁ p₂ q₁ q₂ hne hx₁ hx₂ hle
    let z₁ := rawAttachPt D p₁ q₁
    let z₂ := rawAttachPt D p₂ q₂
    let N : ℕ := max (D.slabOf p₁) (D.slabOf p₂) + 1
    let pt₁ := (stdHandle23HomeoModelH2Cap (D.ε_pos p₁)).symm ⟨q₁.1, q₁.2.1⟩
    let pt₂ := (stdHandle23HomeoModelH2Cap (D.ε_pos p₂)).symm ⟨q₂.1, q₂.2.1⟩
    have hm₁ : morseModel 2 3 pt₁.1 = -D.ε p₁ := by
      have h := (stdHandle23HomeoModelH2Cap_attach (D.ε_pos p₁) pt₁).mp
      rw [(stdHandle23HomeoModelH2Cap (D.ε_pos p₁)).apply_symm_apply] at h; exact h q₁.2
    have hm₂ : morseModel 2 3 pt₂.1 = -D.ε p₂ := by
      have h := (stdHandle23HomeoModelH2Cap_attach (D.ε_pos p₂) pt₂).mp
      rw [(stdHandle23HomeoModelH2Cap (D.ε_pos p₂)).apply_symm_apply] at h; exact h q₂.2
    have hzr1 : r_sm z₁ < slabCut (2 * N + 2) := by
      rcases rawHandle2_sub_halfBall D p₁ ⟨_, ⟨pt₁.1, pt₁.2, rfl⟩, rfl⟩ with ⟨y, hy, hyEq⟩
      exact lt_trans (hBp_lt_N p₁ z₁ ⟨y, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p₁]) (Metric.ball_subset_closedBall hy), hyEq⟩) (hslab_mono (by omega))
    have hzr2 : r_sm z₂ < slabCut (2 * N + 2) := by
      rcases rawHandle2_sub_halfBall D p₂ ⟨_, ⟨pt₂.1, pt₂.2, rfl⟩, rfl⟩ with ⟨y, hy, hyEq⟩
      exact lt_trans (hBp_lt_N p₂ z₂ ⟨y, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p₂]) (Metric.ball_subset_closedBall hy), hyEq⟩) (hslab_mono (by omega))
    have hdn1 := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p₁ q₁ hzr1
    have hdn2 := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p₂ q₂ hzr2
    have hF1 : F z₁ = v - D.ε p₁ := F_rawAttachPt D p₁ q₁
    have hF2 : F z₂ = v - D.ε p₂ := F_rawAttachPt D p₂ q₂
    have hF1_ge : a ≤ F z₁ := by
      have : D.ε p₁ ≤ (v - a) / 4000 := (D.ε_le_gap p₁).trans (by linarith [min_le_left (v - a) (b - v)])
      linarith
    have hF2_ge : a ≤ F z₂ := by
      have : D.ε p₂ ≤ (v - a) / 4000 := (D.ε_le_gap p₂).trans (by linarith [min_le_left (v - a) (b - v)])
      linarith
    have hav1 : ∀ τ ∈ Set.uIcc 0 (a - (v - D.ε p₁)), O.Φ_N N τ z₁ ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_ge (by linarith)] at hτ
      exact fun h => hdn1.2.1 τ hτ (obsSet_subset_clObsSet D h)
    have hav2 : ∀ τ ∈ Set.uIcc 0 (a - (v - D.ε p₂)), O.Φ_N N τ z₂ ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_ge (by linarith)] at hτ
      exact fun h => hdn2.2.1 τ hτ (obsSet_subset_clObsSet D h)
    have hEq_x : O.Φ_N N (a - (v - D.ε p₁)) z₁ = O.Φ_N N (a - (v - D.ε p₂)) z₂ := by
      have hx := congrArg Subtype.val (hx₁.trans hx₂.symm)
      change O.Φ_ext (a - (v - D.ε p₁)) z₁ = O.Φ_ext (a - (v - D.ε p₂)) z₂ at hx
      rw [O.Φ_ext_eq_N N z₁ _ hzr1 hF1_ge (by linarith [D.ε_pos p₁]) (by linarith) (by linarith) hav1 _ Set.right_mem_uIcc,
        O.Φ_ext_eq_N N z₂ _ hzr2 hF2_ge (by linarith [D.ε_pos p₂]) (by linarith) (by linarith) hav2 _ Set.right_mem_uIcc] at hx
      exact hx
    have hhit : O.Φ_N N (D.ε p₁ - D.ε p₂) z₁ = z₂ := by
      have h := congrArg (O.Φ_N N (-(a - (v - D.ε p₂)))) hEq_x
      simp only [O.ΦN_add, neg_add_cancel, O.ΦN_zero] at h
      have hsub : -(a - (v - D.ε p₂)) + (a - (v - D.ε p₁)) = D.ε p₁ - D.ε p₂ := by ring
      rwa [hsub] at h
    have hz₂_H : z₂ ∈ rawHandle2 D p₂ := ⟨_, ⟨pt₂.1, pt₂.2, rfl⟩, rfl⟩
    exact hdn1.2.2.1 (D.ε p₁ - D.ε p₂) ⟨by linarith, by linarith⟩ p₂ hne.symm (hhit.symm ▸ hz₂_H)
  have hattach_lf : LocallyFinite (fun p => Set.range (attach2Map p)) := by
    intro x
    obtain ⟨N, hN⟩ := hslab_unbdd x.1
    refine ⟨{z : M_a | r_sm z.1 < slabCut (2 * N + 2)},
      (isOpen_lt (hr_cont.comp continuous_subtype_val) continuous_const).mem_nhds hN, ?_⟩
    refine (D.slabOf_fin (2 * N + 4)).subset ?_
    rintro p ⟨x', ⟨q, hx'⟩, hx'r⟩
    by_contra hgt
    have hgt' : 2 * N + 4 < D.slabOf p := Nat.lt_of_not_ge hgt
    let pt := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩
    let z₀ := rawAttachPt D p q
    have hmod : morseModel 2 3 pt.1 = -D.ε p := by
      have h := (stdHandle23HomeoModelH2Cap_attach (D.ε_pos p) pt).mp
      rw [(stdHandle23HomeoModelH2Cap (D.ε_pos p)).apply_symm_apply] at h; exact h q.2
    have hzr : r_sm z₀ < slabCut (2 * D.slabOf p + 2) := by
      rcases rawHandle2_sub_halfBall D p ⟨_, ⟨pt.1, pt.2, rfl⟩, rfl⟩ with ⟨y, hy, hyEq⟩
      exact hBp_lt_N p z₀ ⟨y, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hy), hyEq⟩
    have hdn := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzr
    have hFz0 : F z₀ = v - D.ε p := F_rawAttachPt D p q
    have hFz0_ge : a ≤ F z₀ := by
      have : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
      linarith
    have hx'_eq : O.Φ_N (D.slabOf p) (a - (v - D.ε p)) z₀ = x'.1 := by
      rw [← hattach_eq_N p q, hx']
    have hrev_avoid : ∀ s ∈ Set.uIcc 0 ((v - D.ε p) - a), O.Φ_N (D.slabOf p) s x'.1 ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_le (by linarith)] at hs
      rw [← hx'_eq, O.ΦN_add]
      exact fun h => hdn.2.1 (s + (a - (v - D.ε p))) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (obsSet_subset_clObsSet D h)
    have hx'r_big : r_sm x'.1 < slabCut (2 * D.slabOf p + 2) := lt_trans hx'r (hslab_mono (by omega))
    have hagree := O.agree_N (D.slabOf p) N x'.1 ((v - D.ε p) - a) hx'r_big hx'r
      (by rw [x'.2]) (by rw [x'.2]; linarith) (by rw [x'.2]; linarith) (by rw [x'.2]; linarith [D.ε_pos p]) hrev_avoid
    have hrev_avoidN : ∀ s ∈ Set.uIcc 0 ((v - D.ε p) - a), O.Φ_N N s x'.1 ∉ obsSet D := fun s hs => by
      rw [← hagree s hs]; exact hrev_avoid s hs
    have htrN := O.trap_N N x'.1 ((v - D.ε p) - a) hx'r (by rw [x'.2]) (by rw [x'.2]; linarith)
      (by rw [x'.2]; linarith) (by rw [x'.2]; linarith [D.ε_pos p]) hrev_avoidN ((v - D.ε p) - a) Set.right_mem_uIcc
    have hz0_eq : O.Φ_N N ((v - D.ε p) - a) x'.1 = z₀ := by
      rw [← hagree ((v - D.ε p) - a) Set.right_mem_uIcc, ← hx'_eq, O.ΦN_add,
        show (v - D.ε p) - a + (a - (v - D.ε p)) = 0 by ring, O.ΦN_zero]
    rw [hz0_eq] at htrN
    have hz0_slab : z₀ ∈ wallFreeSlabOn r_sm slabCut δ_wall (D.slabOf p) := by
      rcases rawHandle2_sub_halfBall D p ⟨_, ⟨pt.1, pt.2, rfl⟩, rfl⟩ with ⟨y, hy, hyEq⟩
      exact D.BR_sub_slab p ⟨y, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hy), hyEq⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : D.slabOf p ≠ 0) with ⟨mp, hmp⟩
    rw [hmp] at hz0_slab
    have h1 := wallFreeSlabOn_gt_slabCut hδ_pos hz0_slab
    have h2 : slabCut (2 * N + 3) ≤ slabCut mp := hslab_mono.monotone (by omega)
    linarith [htrN.1]
  exact ⟨hattach_cont, hattach_inj, hattach_disj, hattach_lf⟩

private def traj_belt2Map
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    CritInStrip5D F a b → ModelBelt2 → {x : X // F x = b} := fun p q =>
  traj_loTube hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O p
    (⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1, by
      have h1 : ‖(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.2
      rw [mem_closedBall_zero_iff]; linarith⟩,
     ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1,
      (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr q.2⟩)

private lemma traj_raw_corner_eq
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) :
    ∀ p (q : ModelA2) (hB : q.1 ∈ ModelBelt2),
      rawAttachPt D p q = rawTubePt D p
        ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1, by
          have h1 : ‖(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1‖ ≤ 1 :=
            mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.2
          rw [mem_closedBall_zero_iff]; linarith⟩
        ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1,
          (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr hB⟩ := fun p q hB => by
  unfold rawAttachPt rawTubePt
  congr 2
  exact stdHandle23HomeoModelH2Cap_symm_belt (D.ε_pos p) ⟨q.1, hB⟩

set_option maxHeartbeats 800000 in
private lemma traj_avoid_down
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    let belt2Map := traj_belt2Map hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
    ∀ (y : {x : X // F x = b}),
      y ∉ (⋃ p, belt2Map p '' {q : ModelBelt2 | q.1 ∉ ModelA2}) →
      ∀ (N : ℕ), r_sm y.1 < slabCut (2 * N + 2) →
        (∀ τ ∈ Set.Icc (a - b) 0, O.Φ_N N τ y.1 ∉ clObsSet D) ∧
        (∀ τ ∈ Set.Icc (a - b) 0, ∀ p, O.Φ_N N τ y.1 ∈ rawHandle2 D p ↔
          ∃ (q : ModelBelt2) (_hA : q.1 ∈ ModelA2), y = belt2Map p q ∧ τ = (v - D.ε p) - b) := by
    intro belt2Map y hy_out N hyr
    have hr_cont : Continuous r_sm := hr_sm.continuous
    have hΦN_cont : ∀ M, Continuous (Function.uncurry (O.Φ_N M)) := fun M => (O.ΦN_sm M).continuous
    have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
    have hraw_corner_eq := traj_raw_corner_eq D
    have hγ_cont : Continuous (fun τ => O.Φ_N N τ y.1) :=
      (hΦN_cont N).comp (continuous_id.prodMk continuous_const)
    -- Step 3a: `y.1` cannot hit `clObsSet D` on `[a - b, 0]`!
    have hno_clObs : ∀ τ ∈ Set.Icc (a - b) 0, O.Φ_N N τ y.1 ∉ clObsSet D := by
      by_contra hnot; push Not at hnot
      let Hit : Set ℝ := {τ ∈ Set.Icc (a - b) 0 | O.Φ_N N τ y.1 ∈ clObsSet D}
      have hHit_ne : Hit.Nonempty := by rcases hnot with ⟨τ, hτ, hm⟩; exact ⟨τ, hτ, hm⟩
      have hHit_cl : IsClosed Hit :=
        isClosed_Icc.inter ((isClosed_clObsSet hr_cont hslab_mono hslab_unbdd hδ_pos D).preimage hγ_cont)
      let τ₁ : ℝ := sSup Hit
      have hτ₁_mem : τ₁ ∈ Hit := hHit_cl.csSup_mem hHit_ne ⟨0, fun _ h => h.1.2⟩
      have hτ₁_neg : τ₁ < 0 := lt_of_le_of_ne hτ₁_mem.1.2 fun h0 => by
        have h0' := hτ₁_mem.2; rw [h0, O.ΦN_zero N] at h0'
        rcases Set.mem_iUnion.mp h0' with ⟨p, z, hz, hzEq⟩
        have hFb : F y.1 = b := y.2
        rw [← hzEq, D.φ_quad p z (D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall
          (by linarith [sqrt_eps_div_four_lt_half_R D p, D.R_pos p]) hz)), morseQuad_eq_pos_sub_neg] at hFb
        have hysq : ‖z‖ ^ 2 ≤ D.ε p / 4 := by
          have hny : ‖z‖ ≤ Real.sqrt (D.ε p / 4) := mem_closedBall_zero_iff.mp hz
          have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ D.ε p / 4 by linarith [D.ε_pos p])
          nlinarith [norm_nonneg z, Real.sqrt_nonneg (D.ε p / 4)]
        have hsum : negNormSq 2 5 z + posNormSq 2 5 z = ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
          simp [negNormSq, posNormSq, Finset.sum_filter, Fin.sum_univ_five, Real.norm_eq_abs]; ring
        have hneg_nn : 0 ≤ negNormSq 2 5 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
        linarith
      have hav₁ : ∀ s ∈ Set.uIcc 0 τ₁, O.Φ_N N s y.1 ∉ obsSet D := fun s hs => by
        rw [Set.uIcc_of_ge hτ₁_neg.le] at hs
        rcases eq_or_lt_of_le hs.1 with rfl | hlt
        · intro hobs
          have hev := hγ_cont.continuousAt.eventually ((isOpen_obsSet D).mem_nhds hobs)
          obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
          let s' : ℝ := min 0 (τ₁ + δ / 2)
          have hs'_gt : τ₁ < s' := lt_min hτ₁_neg (by linarith)
          have hs'_dist : dist s' τ₁ < δ := by
            rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_right 0 (τ₁ + δ / 2)]
          exact not_lt.mpr (le_csSup (s := Hit) ⟨0, fun _ h => h.1.2⟩
            ⟨⟨hτ₁_mem.1.1.trans hs'_gt.le, min_le_left _ _⟩, obsSet_subset_clObsSet D (hδ_sub hs'_dist)⟩) hs'_gt
        · intro hobs
          exact not_lt.mpr (le_csSup (s := Hit) ⟨0, fun _ h => h.1.2⟩
            ⟨⟨hτ₁_mem.1.1.trans hlt.le, hs.2⟩, obsSet_subset_clObsSet D hobs⟩) hlt
      have htr₁ := O.trap_N N y.1 τ₁ hyr (by rw [y.2]; linarith) (by rw [y.2])
        (by rw [y.2]; linarith [hτ₁_mem.1.1]) (by rw [y.2]; linarith [hτ₁_mem.1.2]) hav₁
      rcases Set.mem_iUnion.mp hτ₁_mem.2 with ⟨p, z₁, hz₁_cb, hz₁_eq⟩
      have hε := D.ε_pos p; have hεR := D.ε_le_R p; have hRp := D.R_pos p
      have hz₁_cb_half : z₁ ∈ Metric.closedBall (0 : Euc5) (D.R p / 2) :=
        Metric.closedBall_subset_closedBall (sqrt_eps_div_four_lt_half_R D p).le hz₁_cb
      have hz₁_tgt : z₁ ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hz₁_cb_half)
      -- Follow forward from `τ₁` inside `closedBall 0 (D.R p / 2)`: since `O.Φ_N N 0 y.1 = y.1 ∉ B_p`,
      -- take first exit `τ_ex ∈ (τ₁, 0]` from `ball 0 (D.R p / 2)`!
      let Ex : Set ℝ := {s ∈ Set.Icc τ₁ 0 | O.Φ_N N s y.1 ∉ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2)}
      have h0_not_in : O.Φ_N N 0 y.1 ∉ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
        rw [O.ΦN_zero N]
        rintro ⟨w, hw, hwEq⟩
        have hF_lt := (D.BR_sub_int_strip p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw))).2
        rw [hwEq, y.2] at hF_lt; exact lt_irrefl b hF_lt
      have hEx_ne : Ex.Nonempty := ⟨0, ⟨hτ₁_neg.le, le_rfl⟩, h0_not_in⟩
      have hball_open : IsOpen ((D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2)) := by
        have hsub : Metric.ball (0 : Euc5) (D.R p / 2) ⊆ (D.φ p).target := fun w hw =>
          D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw))
        have hEq : (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) =
            (D.φ p).source ∩ (D.φ p) ⁻¹' Metric.ball (0 : Euc5) (D.R p / 2) := by
          ext w; constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨(D.φ p).map_target (hsub hu), by rw [Set.mem_preimage, (D.φ p).right_inv (hsub hu)]; exact hu⟩
          · rintro ⟨hw, hφw⟩; exact ⟨D.φ p w, hφw, (D.φ p).left_inv hw⟩
        rw [hEq]; exact (D.φ p).continuousOn.isOpen_inter_preimage (D.φ p).open_source Metric.isOpen_ball
      have hEx_cl : IsClosed Ex := isClosed_Icc.inter (hball_open.isClosed_compl.preimage hγ_cont)
      let τ_ex : ℝ := sInf Ex
      have hτex_mem : τ_ex ∈ Ex := hEx_cl.csInf_mem hEx_ne ⟨τ₁, fun _ h => h.1.1⟩
      have hτex_gt : τ₁ < τ_ex := lt_of_le_of_ne hτex_mem.1.1 fun h => by
        have h' := hτex_mem.2; rw [← h, ← hz₁_eq] at h'
        exact h' ⟨z₁, Metric.closedBall_subset_ball (sqrt_eps_div_four_lt_half_R D p) hz₁_cb, rfl⟩
      have hin_ball : ∀ s ∈ Set.Icc τ₁ τ_ex, O.Φ_N N s y.1 ∈ (D.φ p).symm ''
          (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := by
        intro s hs
        have hnot0 : O.Φ_N N s y.1 ∉ obsSet D := hav₁ s (by rw [Set.uIcc_of_ge hτ₁_neg.le]; exact ⟨hs.1, hs.2.trans hτex_mem.1.2⟩)
        have hmem_cb : O.Φ_N N s y.1 ∈ (D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2) := by
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · have hsub : Set.Ico τ₁ τ_ex ⊆ (fun τ => O.Φ_N N τ y.1) ⁻¹' ((D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2)) :=
              fun τ hτ => by
                have hin' : O.Φ_N N τ y.1 ∈ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
                  by_contra hno
                  exact not_lt.mpr (csInf_le (s := Ex) ⟨τ₁, fun _ h => h.1.1⟩ ⟨⟨hτ.1, hτ.2.le.trans hτex_mem.1.2⟩, hno⟩) hτ.2
                rcases hin' with ⟨w, hw, hwEq⟩; exact ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩
            have hKcl : IsClosed ((D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2)) :=
              ((isCompact_closedBall (0 : Euc5) _).image_of_continuousOn
                ((D.φ p).continuousOn_symm.mono fun w hw => D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hw))).isClosed
            exact closure_minimal hsub (hKcl.preimage hγ_cont) (by rw [closure_Ico hτex_gt.ne]; exact ⟨hτex_gt.le, le_rfl⟩)
          · have hin' : O.Φ_N N s y.1 ∈ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
              by_contra hno
              exact not_lt.mpr (csInf_le (s := Ex) ⟨τ₁, fun _ h => h.1.1⟩ ⟨⟨hs.1, hlt.le.trans hτex_mem.1.2⟩, hno⟩) hlt
            rcases hin' with ⟨w, hw, hwEq⟩; exact ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩
        rcases hmem_cb with ⟨w, hw, hwEq⟩
        refine ⟨w, ⟨hw, fun h0 => hnot0 ?_⟩, hwEq⟩
        rw [← hwEq, h0]; exact Set.mem_iUnion.mpr ⟨p, 0, Metric.mem_ball_self (Real.sqrt_pos.mpr (by positivity)), rfl⟩
      have hexact := O.morse23_exact_on_segment hF_sm hτex_gt.le
        (fun s hs => (htr₁ s (by rw [Set.uIcc_of_ge hτ₁_neg.le]; exact ⟨hs.1, hs.2.trans hτex_mem.1.2⟩)).2.2) hin_ball
      dsimp only at hexact
      have hφ1 : D.φ p (O.Φ_N N τ₁ y.1) = z₁ := by rw [← hz₁_eq, (D.φ p).right_inv hz₁_tgt]
      let u₁ := ((prodEucIso 2 3).symm z₁).1
      let v₁ := ((prodEucIso 2 3).symm z₁).2
      have hnsq1 : ‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 ≤ D.ε p / 4 := by
        have h1 : ‖z₁‖ ^ 2 = ‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 := by
          have := (prodEucIso 2 3).apply_symm_apply z₁; rw [← this, prodEucIso_norm_sq]
        have hny : ‖z₁‖ ≤ Real.sqrt (D.ε p / 4) := mem_closedBall_zero_iff.mp hz₁_cb
        have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ D.ε p / 4 by positivity)
        nlinarith [norm_nonneg z₁, Real.sqrt_nonneg (D.ε p / 4)]
      -- At `τ_ex`, `‖y(τ_ex)‖ = D.R p / 2`, while `‖u(τ_ex)‖² ≤ ‖u₁‖² ≤ D.ε p / 4`,
      -- so `‖v(τ_ex)‖² = (D.R p / 2)² - ‖u(τ_ex)‖² > D.ε p`!
      rcases hin_ball τ_ex ⟨hτex_gt.le, le_rfl⟩ with ⟨z_ex, ⟨hzex_cb, _⟩, hzex_eq⟩
      have hzex_tgt : z_ex ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hzex_cb)
      have hφex : D.φ p (O.Φ_N N τ_ex y.1) = z_ex := by rw [← hzex_eq, (D.φ p).right_inv hzex_tgt]
      have hzex_norm : ‖z_ex‖ = D.R p / 2 := by
        refine le_antisymm (mem_closedBall_zero_iff.mp hzex_cb) ?_
        by_contra hlt; push Not at hlt
        exact hτex_mem.2 ⟨z_ex, Metric.mem_ball.mpr (by rwa [dist_zero_right]), hzex_eq⟩
      have hmono_ex := hexact.2.1 τ₁ ⟨le_rfl, hτex_gt.le⟩ τ_ex ⟨hτex_gt.le, le_rfl⟩ hτex_gt.le
      rw [hφ1, hφex] at hmono_ex
      have hv_ex_gt : D.ε p < ‖((prodEucIso 2 3).symm z_ex).2‖ ^ 2 := by
        have h1 : ‖z_ex‖ ^ 2 = ‖((prodEucIso 2 3).symm z_ex).1‖ ^ 2 + ‖((prodEucIso 2 3).symm z_ex).2‖ ^ 2 := by
          have hiso : prodEucIso 2 3 (((prodEucIso 2 3).symm z_ex).1, ((prodEucIso 2 3).symm z_ex).2) = z_ex :=
            (prodEucIso 2 3).apply_symm_apply z_ex
          conv_lhs => rw [← hiso]
          rw [prodEucIso_norm_sq]
        rw [hzex_norm] at h1
        nlinarith [sq_nonneg ‖v₁‖]
      -- By IVT on `s ↦ ‖v(s)‖²` on `[τ₁, τ_ex]`, there exists `τ* ∈ [τ₁, τ_ex]` with `‖v(τ*)‖² = D.ε p`!
      have hv_cont : ContinuousOn (fun s => ‖((prodEucIso 2 3).symm (D.φ p (O.Φ_N N s y.1))).2‖ ^ 2) (Set.Icc τ₁ τ_ex) := by
        have hφ_cont : ContinuousOn (fun s => D.φ p (O.Φ_N N s y.1)) (Set.Icc τ₁ τ_ex) :=
          (D.φ p).continuousOn.comp hγ_cont.continuousOn fun s hs => by
            rcases hin_ball s hs with ⟨w, ⟨hw, _⟩, hwEq⟩
            rw [← hwEq]; exact (D.φ p).map_target (D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hw))
        exact ((continuous_norm.comp (continuous_snd.comp (prodEucIso 2 3).symm.continuous)).pow 2).comp_continuousOn hφ_cont
      have hmem_ivt : D.ε p ∈ Set.Icc (‖v₁‖ ^ 2) (‖((prodEucIso 2 3).symm z_ex).2‖ ^ 2) :=
        ⟨by linarith [sq_nonneg ‖u₁‖], hv_ex_gt.le⟩
      have hivt := intermediate_value_Icc hτex_gt.le hv_cont (by rw [hφ1, hφex]; exact hmem_ivt)
      obtain ⟨τs, hτs_Icc, hτs_eq⟩ := hivt
      rcases hin_ball τs hτs_Icc with ⟨z_s, ⟨hzs_cb, _⟩, hzs_eq⟩
      have hzs_tgt : z_s ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hzs_cb)
      have hφs : D.φ p (O.Φ_N N τs y.1) = z_s := by rw [← hzs_eq, (D.φ p).right_inv hzs_tgt]
      let u_s := ((prodEucIso 2 3).symm z_s).1
      let v_s := ((prodEucIso 2 3).symm z_s).2
      dsimp only at hτs_eq
      rw [hφs] at hτs_eq
      have hu_s_lt : ‖u_s‖ ^ 2 < 2 * D.ε p := by
        have hms := hexact.2.1 τ₁ ⟨le_rfl, hτex_gt.le⟩ τs hτs_Icc hτs_Icc.1
        rw [hφ1, hφs] at hms
        linarith [sq_nonneg ‖v₁‖]
      -- Construct `q_s : ModelBelt2` with `q_s.1 ∉ ModelA2` such that `y = belt2Map p q_s`!
      have hst_mem : (u_s, v_s) ∈ StdHandle23 (D.ε p) := by
        refine ⟨?_, hτs_eq.le⟩
        unfold morseModel; linarith
      let qH : ModelH2 := stdHandle23HomeoModelH2Cap (D.ε_pos p) ⟨(u_s, v_s), hst_mem⟩
      have hqH_belt : qH.1 ∈ ModelBelt2 := (stdHandle23HomeoModelH2Cap_belt (D.ε_pos p) _).mpr hτs_eq
      have hqH_notA : qH.1 ∉ ModelA2 := by
        rw [stdHandle23HomeoModelH2Cap_attach (D.ε_pos p)]
        unfold morseModel; linarith
      let qB : ModelBelt2 := ⟨qH.1, hqH_belt⟩
      have hy_eq_belt : y = belt2Map p qB := by
        apply Subtype.ext
        let w_q : Metric.closedBall (0 : Euc 2) 2 := ⟨(modelH2ToDiskCap one_pos qH).1.1, by
          have h1 := mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos qH).1.2
          rw [mem_closedBall_zero_iff]; linarith⟩
        let θ_q : unitSphere 3 := ⟨(modelH2ToDiskCap one_pos qH).2.1,
          (modelH2ToDiskCap_mem_ModelBelt2 one_pos qH).mpr hqH_belt⟩
        have hraw_eq : rawTubePt D p w_q θ_q = O.Φ_N N τs y.1 := by
          have hsym := stdHandle23HomeoModelH2Cap_symm_belt (D.ε_pos p) qB
          have hleft : ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm qH).1 = (u_s, v_s) :=
            congrArg Subtype.val ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm_apply_apply _)
          have heq_p : (Real.sqrt (2 * D.ε p) • w_q.1, Real.sqrt (D.ε p) • θ_q.1) = (u_s, v_s) :=
            hsym.symm.trans hleft
          rw [← hzs_eq]
          unfold rawTubePt
          rw [heq_p, (prodEucIso 2 3).apply_symm_apply z_s]
        have hF_s : F (rawTubePt D p w_q θ_q) = b + τs := by
          rw [hraw_eq]
          have h1 := (htr₁ τs (by rw [Set.uIcc_of_ge hτ₁_neg.le]; exact ⟨hτs_Icc.1, hτs_Icc.2.trans hτex_mem.1.2⟩)).2.1
          rw [y.2] at h1; exact h1
        have hzr_s : r_sm (rawTubePt D p w_q θ_q) < slabCut (2 * (N + 1) + 2) := by
          rw [hraw_eq]
          have h1 := (htr₁ τs (by rw [Set.uIcc_of_ge hτ₁_neg.le]; exact ⟨hτs_Icc.1, hτs_Icc.2.trans hτex_mem.1.2⟩)).1
          exact lt_trans h1 (hslab_mono (by omega))
        have hyr_big : r_sm y.1 < slabCut (2 * (N + 1) + 2) := lt_trans hyr (hslab_mono (by omega))
        have hagree := O.agree_N N (N + 1) y.1 τ₁ hyr hyr_big (by rw [y.2]; linarith) (by rw [y.2])
          (by rw [y.2]; linarith [hτ₁_mem.1.1]) (by rw [y.2]; linarith [hτ₁_mem.1.2]) hav₁
        have hraw_eq1 : rawTubePt D p w_q θ_q = O.Φ_N (N + 1) τs y.1 :=
          hraw_eq.trans (hagree τs (by rw [Set.uIcc_of_ge hτ₁_neg.le]; exact ⟨hτs_Icc.1, hτs_Icc.2.trans hτex_mem.1.2⟩))
        have hav_fwd : ∀ s ∈ Set.uIcc 0 (b - F (rawTubePt D p w_q θ_q)),
            O.Φ_N (N + 1) s (rawTubePt D p w_q θ_q) ∉ obsSet D := fun s hs => by
          have hbf : b - F (rawTubePt D p w_q θ_q) = -τs := by linarith
          rw [hbf, Set.uIcc_of_le (by linarith [hτs_Icc.2, hτex_mem.1.2])] at hs
          rw [hraw_eq1, O.ΦN_add]
          have hmem_u : s + τs ∈ Set.uIcc 0 τ₁ := by
            rw [Set.uIcc_of_ge hτ₁_neg.le]; exact ⟨by linarith [hτs_Icc.1, hs.1], by linarith [hs.2]⟩
          rw [← hagree (s + τs) hmem_u]
          exact hav₁ (s + τs) hmem_u
        have hF_s_ge : a ≤ F (rawTubePt D p w_q θ_q) := by linarith [hτ₁_mem.1.1, hτs_Icc.1]
        have hF_s_le : F (rawTubePt D p w_q θ_q) ≤ b := by linarith [hτs_Icc.2, hτex_mem.1.2]
        change y.1 = O.Φ_ext (b - F (rawTubePt D p w_q θ_q)) (rawTubePt D p w_q θ_q)
        rw [O.Φ_ext_eq_N (N + 1) (rawTubePt D p w_q θ_q) (b - F (rawTubePt D p w_q θ_q)) hzr_s
          hF_s_ge hF_s_le (by linarith) (by linarith) hav_fwd _ Set.right_mem_uIcc,
          hF_s, hraw_eq1, O.ΦN_add, show b - (b + τs) + τs = 0 by ring, O.ΦN_zero]
      exact hy_out (Set.mem_iUnion.mpr ⟨p, qB, hqH_notA, hy_eq_belt.symm⟩)
    -- Step 3b: Characterization of `O.Φ_N N τ y.1 ∈ rawHandle2 D p` for `τ ∈ [a - b, 0]`!
    have hav_all : ∀ s ∈ Set.uIcc 0 (a - b), O.Φ_N N s y.1 ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge (by linarith)] at hs
      exact fun h => hno_clObs s hs (obsSet_subset_clObsSet D h)
    have htr_all := O.trap_N N y.1 (a - b) hyr (by rw [y.2]; linarith) (by rw [y.2])
      (by rw [y.2]; linarith) (by rw [y.2]; linarith) hav_all
    refine ⟨hno_clObs, ?_⟩
    intro τ hτ p
    constructor
    · intro hH
      have hε := D.ε_pos p; have hεR := D.ε_le_R p; have hRp := D.R_pos p
      rcases hH with ⟨_, ⟨⟨u₀, v₀⟩, hst0, rfl⟩, hz0_eq⟩
      let z₀ : Euc5 := prodEucIso 2 3 (u₀, v₀)
      have hz0_ball : z₀ ∈ Metric.ball (0 : Euc5) (D.R p / 2) := by
        rw [Metric.mem_ball, dist_zero_right]
        have := stdHandle23_norm_sq_le hε hst0
        nlinarith [norm_nonneg z₀]
      have hz0_tgt : z₀ ∈ (D.φ p).target :=
        D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz0_ball))
      -- Follow forward from `τ` to first exit `τ_ex ∈ (τ, 0]` from `ball 0 (D.R p / 2)`:
      let Ex : Set ℝ := {s ∈ Set.Icc τ 0 | O.Φ_N N s y.1 ∉ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2)}
      have h0_not_in : O.Φ_N N 0 y.1 ∉ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
        rw [O.ΦN_zero N]; rintro ⟨w, hw, hwEq⟩
        have hF_lt := (D.BR_sub_int_strip p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw))).2
        rw [hwEq, y.2] at hF_lt; exact lt_irrefl b hF_lt
      have hball_open : IsOpen ((D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2)) := by
        have hsub : Metric.ball (0 : Euc5) (D.R p / 2) ⊆ (D.φ p).target := fun w hw =>
          D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw))
        have hEq : (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) =
            (D.φ p).source ∩ (D.φ p) ⁻¹' Metric.ball (0 : Euc5) (D.R p / 2) := by
          ext w; constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨(D.φ p).map_target (hsub hu), by rw [Set.mem_preimage, (D.φ p).right_inv (hsub hu)]; exact hu⟩
          · rintro ⟨hw, hφw⟩; exact ⟨D.φ p w, hφw, (D.φ p).left_inv hw⟩
        rw [hEq]; exact (D.φ p).continuousOn.isOpen_inter_preimage (D.φ p).open_source Metric.isOpen_ball
      have hEx_cl : IsClosed Ex := isClosed_Icc.inter (hball_open.isClosed_compl.preimage hγ_cont)
      let τ_ex : ℝ := sInf Ex
      have hτex_mem : τ_ex ∈ Ex := hEx_cl.csInf_mem ⟨0, ⟨hτ.2, le_rfl⟩, h0_not_in⟩ ⟨τ, fun _ h => h.1.1⟩
      have hτex_gt : τ < τ_ex := lt_of_le_of_ne hτex_mem.1.1 fun h => by
        have h' := hτex_mem.2; rw [← h, ← hz0_eq] at h'; exact h' ⟨z₀, hz0_ball, rfl⟩
      have hin_ball : ∀ s ∈ Set.Icc τ τ_ex, O.Φ_N N s y.1 ∈ (D.φ p).symm ''
          (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := by
        intro s hs
        have hnot0 : O.Φ_N N s y.1 ∉ obsSet D :=
          hav_all s (by rw [Set.uIcc_of_ge (by linarith)]; exact ⟨hτ.1.trans hs.1, hs.2.trans hτex_mem.1.2⟩)
        have hmem_cb : O.Φ_N N s y.1 ∈ (D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2) := by
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · have hsub : Set.Ico τ τ_ex ⊆ (fun s' => O.Φ_N N s' y.1) ⁻¹' ((D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2)) :=
              fun s' hs' => by
                have hin' : O.Φ_N N s' y.1 ∈ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
                  by_contra hno
                  exact not_lt.mpr (csInf_le (s := Ex) ⟨τ, fun _ h => h.1.1⟩ ⟨⟨hs'.1, hs'.2.le.trans hτex_mem.1.2⟩, hno⟩) hs'.2
                rcases hin' with ⟨w, hw, hwEq⟩; exact ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩
            have hKcl : IsClosed ((D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2)) :=
              ((isCompact_closedBall (0 : Euc5) _).image_of_continuousOn
                ((D.φ p).continuousOn_symm.mono fun w hw => D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hw))).isClosed
            exact closure_minimal hsub (hKcl.preimage hγ_cont) (by rw [closure_Ico hτex_gt.ne]; exact ⟨hτex_gt.le, le_rfl⟩)
          · have hin' : O.Φ_N N s y.1 ∈ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
              by_contra hno
              exact not_lt.mpr (csInf_le (s := Ex) ⟨τ, fun _ h => h.1.1⟩ ⟨⟨hs.1, hlt.le.trans hτex_mem.1.2⟩, hno⟩) hlt
            rcases hin' with ⟨w, hw, hwEq⟩; exact ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩
        rcases hmem_cb with ⟨w, hw, hwEq⟩
        refine ⟨w, ⟨hw, fun h0 => hnot0 ?_⟩, hwEq⟩
        rw [← hwEq, h0]; exact Set.mem_iUnion.mpr ⟨p, 0, Metric.mem_ball_self (Real.sqrt_pos.mpr (by positivity)), rfl⟩
      have hexact := O.morse23_exact_on_segment hF_sm hτex_gt.le
        (fun s hs => (htr_all s (by rw [Set.uIcc_of_ge (by linarith)]; exact ⟨hτ.1.trans hs.1, hs.2.trans hτex_mem.1.2⟩)).2.2) hin_ball
      dsimp only at hexact
      have hφ0 : D.φ p (O.Φ_N N τ y.1) = z₀ := by rw [← hz0_eq, (D.φ p).right_inv hz0_tgt]
      have hu0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N τ y.1))).1 = u₀ := by
        rw [hφ0]; exact congrArg Prod.fst ((prodEucIso 2 3).symm_apply_apply (u₀, v₀))
      have hv0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N τ y.1))).2 = v₀ := by
        rw [hφ0]; exact congrArg Prod.snd ((prodEucIso 2 3).symm_apply_apply (u₀, v₀))
      rcases hin_ball τ_ex ⟨hτex_gt.le, le_rfl⟩ with ⟨z_ex, ⟨hzex_cb, _⟩, hzex_eq⟩
      have hzex_tgt : z_ex ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hzex_cb)
      have hφex : D.φ p (O.Φ_N N τ_ex y.1) = z_ex := by rw [← hzex_eq, (D.φ p).right_inv hzex_tgt]
      have hzex_norm : ‖z_ex‖ = D.R p / 2 := by
        refine le_antisymm (mem_closedBall_zero_iff.mp hzex_cb) ?_
        by_contra hlt; push Not at hlt
        exact hτex_mem.2 ⟨z_ex, Metric.mem_ball.mpr (by rwa [dist_zero_right]), hzex_eq⟩
      have hmono_ex := hexact.2.1 τ ⟨le_rfl, hτex_gt.le⟩ τ_ex ⟨hτex_gt.le, le_rfl⟩ hτex_gt.le
      rw [hu0_eq, hv0_eq, hφex] at hmono_ex
      have hu0_le : ‖u₀‖ ^ 2 ≤ 2 * D.ε p := by
        have h1 : -D.ε p ≤ -‖u₀‖ ^ 2 + ‖v₀‖ ^ 2 := hst0.1
        linarith [hst0.2]
      have hv_ex_gt : D.ε p < ‖((prodEucIso 2 3).symm z_ex).2‖ ^ 2 := by
        have h1 : ‖z_ex‖ ^ 2 = ‖((prodEucIso 2 3).symm z_ex).1‖ ^ 2 + ‖((prodEucIso 2 3).symm z_ex).2‖ ^ 2 := by
          have hiso : prodEucIso 2 3 (((prodEucIso 2 3).symm z_ex).1, ((prodEucIso 2 3).symm z_ex).2) = z_ex :=
            (prodEucIso 2 3).apply_symm_apply z_ex
          conv_lhs => rw [← hiso]
          rw [prodEucIso_norm_sq]
        rw [hzex_norm] at h1; nlinarith
      have hv_cont : ContinuousOn (fun s => ‖((prodEucIso 2 3).symm (D.φ p (O.Φ_N N s y.1))).2‖ ^ 2) (Set.Icc τ τ_ex) := by
        have hφ_cont : ContinuousOn (fun s => D.φ p (O.Φ_N N s y.1)) (Set.Icc τ τ_ex) :=
          (D.φ p).continuousOn.comp hγ_cont.continuousOn fun s hs => by
            rcases hin_ball s hs with ⟨w, ⟨hw, _⟩, hwEq⟩
            rw [← hwEq]; exact (D.φ p).map_target (D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hw))
        exact ((continuous_norm.comp (continuous_snd.comp (prodEucIso 2 3).symm.continuous)).pow 2).comp_continuousOn hφ_cont
      have hivt := intermediate_value_Icc hτex_gt.le hv_cont
        (by rw [hv0_eq, hφex]; exact ⟨hst0.2, hv_ex_gt.le⟩)
      obtain ⟨τs, hτs_Icc, hτs_eq⟩ := hivt
      rcases hin_ball τs hτs_Icc with ⟨z_s, ⟨hzs_cb, _⟩, hzs_eq⟩
      have hzs_tgt : z_s ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hzs_cb)
      have hφs : D.φ p (O.Φ_N N τs y.1) = z_s := by rw [← hzs_eq, (D.φ p).right_inv hzs_tgt]
      let u_s := ((prodEucIso 2 3).symm z_s).1
      let v_s := ((prodEucIso 2 3).symm z_s).2
      dsimp only at hτs_eq
      rw [hφs] at hτs_eq
      have hprod_s := hexact.1 τs hτs_Icc
      rw [hφs, hu0_eq, hv0_eq, hτs_eq] at hprod_s
      have hhyp := stdHandle23_hyperbolic_le hε hst0
      have hu_s_le : ‖u_s‖ ^ 2 ≤ 2 * D.ε p := by nlinarith [hprod_s, hhyp.1]
      have hst_s : (u_s, v_s) ∈ StdHandle23 (D.ε p) := ⟨by unfold morseModel; linarith, hτs_eq.le⟩
      let qH : ModelH2 := stdHandle23HomeoModelH2Cap hε ⟨(u_s, v_s), hst_s⟩
      have hqH_belt : qH.1 ∈ ModelBelt2 := (stdHandle23HomeoModelH2Cap_belt hε _).mpr hτs_eq
      let qB : ModelBelt2 := ⟨qH.1, hqH_belt⟩
      have hy_eq_belt : y = belt2Map p qB := by
        apply Subtype.ext
        let w_q : Metric.closedBall (0 : Euc 2) 2 := ⟨(modelH2ToDiskCap one_pos qH).1.1, by
          have h1 := mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos qH).1.2
          rw [mem_closedBall_zero_iff]; linarith⟩
        let θ_q : unitSphere 3 := ⟨(modelH2ToDiskCap one_pos qH).2.1,
          (modelH2ToDiskCap_mem_ModelBelt2 one_pos qH).mpr hqH_belt⟩
        have hraw_eq : rawTubePt D p w_q θ_q = O.Φ_N N τs y.1 := by
          have hsym := stdHandle23HomeoModelH2Cap_symm_belt hε qB
          have hleft : ((stdHandle23HomeoModelH2Cap hε).symm qH).1 = (u_s, v_s) :=
            congrArg Subtype.val ((stdHandle23HomeoModelH2Cap hε).symm_apply_apply _)
          have heq_p : (Real.sqrt (2 * D.ε p) • w_q.1, Real.sqrt (D.ε p) • θ_q.1) = (u_s, v_s) :=
            hsym.symm.trans hleft
          rw [← hzs_eq]; unfold rawTubePt; rw [heq_p, (prodEucIso 2 3).apply_symm_apply z_s]
        have hF_s : F (rawTubePt D p w_q θ_q) = b + τs := by
          rw [hraw_eq]
          have h1 := (htr_all τs (by rw [Set.uIcc_of_ge (by linarith)]; exact ⟨hτ.1.trans hτs_Icc.1, hτs_Icc.2.trans hτex_mem.1.2⟩)).2.1
          rw [y.2] at h1; exact h1
        have hzr_s : r_sm (rawTubePt D p w_q θ_q) < slabCut (2 * (N + 1) + 2) := by
          rw [hraw_eq]
          have h1 := (htr_all τs (by rw [Set.uIcc_of_ge (by linarith)]; exact ⟨hτ.1.trans hτs_Icc.1, hτs_Icc.2.trans hτex_mem.1.2⟩)).1
          exact lt_trans h1 (hslab_mono (by omega))
        have hyr_big : r_sm y.1 < slabCut (2 * (N + 1) + 2) := lt_trans hyr (hslab_mono (by omega))
        have hagree := O.agree_N N (N + 1) y.1 (a - b) hyr hyr_big (by rw [y.2]; linarith) (by rw [y.2])
          (by rw [y.2]; linarith) (by rw [y.2]; linarith) hav_all
        have hraw_eq1 : rawTubePt D p w_q θ_q = O.Φ_N (N + 1) τs y.1 :=
          hraw_eq.trans (hagree τs (by rw [Set.uIcc_of_ge (by linarith)]; exact ⟨hτ.1.trans hτs_Icc.1, hτs_Icc.2.trans hτex_mem.1.2⟩))
        have hav_fwd : ∀ s ∈ Set.uIcc 0 (b - F (rawTubePt D p w_q θ_q)),
            O.Φ_N (N + 1) s (rawTubePt D p w_q θ_q) ∉ obsSet D := fun s hs => by
          have hbf : b - F (rawTubePt D p w_q θ_q) = -τs := by linarith
          rw [hbf, Set.uIcc_of_le (by linarith [hτs_Icc.2, hτex_mem.1.2])] at hs
          rw [hraw_eq1, O.ΦN_add]
          have hmem_u : s + τs ∈ Set.uIcc 0 (a - b) := by
            rw [Set.uIcc_of_ge (by linarith)]; exact ⟨by linarith [hτ.1, hτs_Icc.1, hs.1], by linarith [hs.2]⟩
          rw [← hagree (s + τs) hmem_u]; exact hav_all (s + τs) hmem_u
        change y.1 = O.Φ_ext (b - F (rawTubePt D p w_q θ_q)) (rawTubePt D p w_q θ_q)
        rw [O.Φ_ext_eq_N (N + 1) (rawTubePt D p w_q θ_q) (b - F (rawTubePt D p w_q θ_q)) hzr_s
          (by linarith [hτ.1, hτs_Icc.1]) (by linarith [hτs_Icc.2, hτex_mem.1.2]) (by linarith) (by linarith)
          hav_fwd _ Set.right_mem_uIcc,
          hF_s, hraw_eq1, O.ΦN_add, show b - (b + τs) + τs = 0 by ring, O.ΦN_zero]
      have hqH_A : qH.1 ∈ ModelA2 := by
        by_contra hnotA
        exact hy_out (Set.mem_iUnion.mpr ⟨p, qB, hnotA, hy_eq_belt.symm⟩)
      have hu_s_eq : ‖u_s‖ ^ 2 = 2 * D.ε p := by
        have hm := (stdHandle23HomeoModelH2Cap_attach hε ⟨(u_s, v_s), hst_s⟩).mp hqH_A
        unfold morseModel at hm; linarith
      have hprod0_eq : ‖u₀‖ ^ 2 * ‖v₀‖ ^ 2 = 2 * D.ε p ^ 2 := by rw [← hprod_s, hu_s_eq]; ring
      have hcorner0 := hhyp.2.mp hprod0_eq
      have hFτ : F (O.Φ_N N τ y.1) = b + τ := by
        have h1 := (htr_all τ (by rw [Set.uIcc_of_ge (by linarith)]; exact hτ)).2.1
        rw [y.2] at h1; exact h1
      have hFτ_eq : F (O.Φ_N N τ y.1) = v - D.ε p := by
        rw [← hz0_eq, D.φ_quad p z₀ hz0_tgt, morseQuad_prodEucIso_23, hcorner0.1]; ring
      exact ⟨qB, hqH_A, hy_eq_belt, by linarith⟩
    · rintro ⟨q, hA, rfl, rfl⟩
      let qA : ModelA2 := ⟨q.1, hA⟩
      let w_q : Metric.closedBall (0 : Euc 2) 2 := ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1, by
        have h1 := mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.2
        rw [mem_closedBall_zero_iff]; linarith⟩
      let θ_q : unitSphere 3 := ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1,
        (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr q.2⟩
      let z₀ := rawTubePt D p w_q θ_q
      have hz0_eq_att : z₀ = rawAttachPt D p qA := (hraw_corner_eq p qA q.2).symm
      have hFz0 : F z₀ = v - D.ε p := by rw [hz0_eq_att]; exact F_rawAttachPt D p qA
      have hz0_H : z₀ ∈ rawHandle2 D p := by
        rw [hz0_eq_att]; exact ⟨_, ⟨_, ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).2, rfl⟩, rfl⟩
      let M : ℕ := max N (D.slabOf p) + 1
      have hzr_z0 : r_sm z₀ < slabCut (2 * M + 2) := by
        rcases rawHandle2_sub_halfBall D p hz0_H with ⟨w, hw, hwEq⟩
        exact lt_trans (hBp_lt_N p z₀ ⟨w, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hw), hwEq⟩)
          (hslab_mono (by omega))
      have hu₀ : ‖Real.sqrt (2 * D.ε p) • w_q.1‖ ^ 2 ≤ 16 * D.ε p := rawTubePt_u_sq_le_16 D p w_q θ_q
      have hup := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p hu₀
        (rawTubePt_coord_norm_sq D p w_q θ_q).2.1 hzr_z0
      have hav_up : ∀ s ∈ Set.uIcc 0 (b - (v - D.ε p)), O.Φ_N M s z₀ ∉ obsSet D := fun s hs => by
        rw [Set.uIcc_of_le (by linarith [D.ε_pos p])] at hs
        exact fun h => hup.2.2.2.2.1 s (by change s ∈ Set.Icc 0 (b - F z₀); rwa [hFz0]) (obsSet_subset_clObsSet D h)
      have hy_eq_M : (belt2Map p q).1 = O.Φ_N M (b - (v - D.ε p)) z₀ := by
        change O.Φ_ext (b - F z₀) z₀ = _
        rw [hFz0]
        exact O.Φ_ext_eq_N M z₀ (b - (v - D.ε p)) hzr_z0
          (by rw [hFz0]; have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)
          (by rw [hFz0]; linarith [D.ε_pos p]) (by rw [hFz0]; linarith) (by rw [hFz0]; linarith)
          hav_up (b - (v - D.ε p)) Set.right_mem_uIcc
      have hagree := O.agree_N N M (belt2Map p q).1 (a - b) hyr (lt_trans hyr (hslab_mono (by omega)))
        (by rw [(belt2Map p q).2]; linarith) (by rw [(belt2Map p q).2])
        (by rw [(belt2Map p q).2]; linarith) (by rw [(belt2Map p q).2]; linarith) hav_all
      rw [hagree ((v - D.ε p) - b) (by rw [Set.uIcc_of_ge (by linarith)]; exact hτ), hy_eq_M, O.ΦN_add,
        show (v - D.ε p) - b + (b - (v - D.ε p)) = 0 by ring, O.ΦN_zero]
      exact hz0_H

set_option maxHeartbeats 800000 in
private lemma traj_avoid_up
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    let attach2Map := traj_attach2Map hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
    ∀ (x : {x : X // F x = a}),
      x ∉ (⋃ p, attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2}) →
      ∀ (N : ℕ), r_sm x.1 < slabCut (2 * N + 2) →
        (∀ τ ∈ Set.Icc 0 (b - a), O.Φ_N N τ x.1 ∉ clObsSet D) ∧
        (∀ τ ∈ Set.Icc 0 (b - a), ∀ p, O.Φ_N N τ x.1 ∈ rawHandle2 D p ↔
          ∃ (q : ModelA2) (_hB : q.1 ∈ ModelBelt2), x = attach2Map p q ∧ τ = (v - D.ε p) - a) := by
    intro attach2Map x hx_out N hxr
    have hr_cont : Continuous r_sm := hr_sm.continuous
    have hΦN_cont : ∀ M, Continuous (Function.uncurry (O.Φ_N M)) := fun M => (O.ΦN_sm M).continuous
    have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
    have hγ_cont : Continuous (fun τ => O.Φ_N N τ x.1) :=
      (hΦN_cont N).comp (continuous_id.prodMk continuous_const)
    have hno_clObs : ∀ τ ∈ Set.Icc 0 (b - a), O.Φ_N N τ x.1 ∉ clObsSet D := by
      by_contra hnot; push Not at hnot
      let Hit : Set ℝ := {τ ∈ Set.Icc 0 (b - a) | O.Φ_N N τ x.1 ∈ clObsSet D}
      have hHit_ne : Hit.Nonempty := by rcases hnot with ⟨τ, hτ, hm⟩; exact ⟨τ, hτ, hm⟩
      have hHit_cl : IsClosed Hit :=
        isClosed_Icc.inter ((isClosed_clObsSet hr_cont hslab_mono hslab_unbdd hδ_pos D).preimage hγ_cont)
      let τ₁ : ℝ := sInf Hit
      have hτ₁_mem : τ₁ ∈ Hit := hHit_cl.csInf_mem hHit_ne ⟨0, fun _ h => h.1.1⟩
      have hτ₁_pos : 0 < τ₁ := lt_of_le_of_ne hτ₁_mem.1.1 fun h0 => by
        have h0' := hτ₁_mem.2; rw [← h0, O.ΦN_zero N] at h0'
        rcases Set.mem_iUnion.mp h0' with ⟨p, z, hz, hzEq⟩
        have hFa : F x.1 = a := x.2
        rw [← hzEq, D.φ_quad p z (D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall
          (by linarith [sqrt_eps_div_four_lt_half_R D p, D.R_pos p]) hz)), morseQuad_eq_pos_sub_neg] at hFa
        have hysq : ‖z‖ ^ 2 ≤ D.ε p / 4 := by
          have hny : ‖z‖ ≤ Real.sqrt (D.ε p / 4) := mem_closedBall_zero_iff.mp hz
          have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ D.ε p / 4 by linarith [D.ε_pos p])
          nlinarith [norm_nonneg z, Real.sqrt_nonneg (D.ε p / 4)]
        have hsum : negNormSq 2 5 z + posNormSq 2 5 z = ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
          simp [negNormSq, posNormSq, Finset.sum_filter, Fin.sum_univ_five, Real.norm_eq_abs]; ring
        have hpos_nn : 0 ≤ posNormSq 2 5 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
        linarith
      have hav₁ : ∀ s ∈ Set.uIcc 0 τ₁, O.Φ_N N s x.1 ∉ obsSet D := fun s hs => by
        rw [Set.uIcc_of_le hτ₁_pos.le] at hs
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · intro hobs
          have hev := hγ_cont.continuousAt.eventually ((isOpen_obsSet D).mem_nhds hobs)
          obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
          let s' : ℝ := max 0 (τ₁ - δ / 2)
          have hs'_lt : s' < τ₁ := max_lt hτ₁_pos (by linarith)
          have hs'_dist : dist s' τ₁ < δ := by
            rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [le_max_right (0 : ℝ) (τ₁ - δ / 2)]
          exact not_lt.mpr (csInf_le (s := Hit) ⟨0, fun _ h => h.1.1⟩
            ⟨⟨le_max_left _ _, hs'_lt.le.trans hτ₁_mem.1.2⟩, obsSet_subset_clObsSet D (hδ_sub hs'_dist)⟩) hs'_lt
        · intro hobs
          exact not_lt.mpr (csInf_le (s := Hit) ⟨0, fun _ h => h.1.1⟩
            ⟨⟨hs.1, hlt.le.trans hτ₁_mem.1.2⟩, obsSet_subset_clObsSet D hobs⟩) hlt
      have htr₁ := O.trap_N N x.1 τ₁ hxr (by rw [x.2]) (by rw [x.2]; linarith)
        (by rw [x.2]; linarith [hτ₁_mem.1.1]) (by rw [x.2]; linarith [hτ₁_mem.1.2]) hav₁
      rcases Set.mem_iUnion.mp hτ₁_mem.2 with ⟨p, z₁, hz₁_cb, hz₁_eq⟩
      have hε := D.ε_pos p; have hεR := D.ε_le_R p; have hRp := D.R_pos p
      have hz₁_cb_half : z₁ ∈ Metric.closedBall (0 : Euc5) (D.R p / 2) :=
        Metric.closedBall_subset_closedBall (sqrt_eps_div_four_lt_half_R D p).le hz₁_cb
      have hz₁_tgt : z₁ ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hz₁_cb_half)
      -- Follow BACKWARD from `τ₁` to first exit `τ_ex ∈ [0, τ₁)` from `ball 0 (D.R p / 2)`:
      let Ex : Set ℝ := {s ∈ Set.Icc 0 τ₁ | O.Φ_N N s x.1 ∉ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2)}
      have h0_not_in : O.Φ_N N 0 x.1 ∉ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
        rw [O.ΦN_zero N]; rintro ⟨w, hw, hwEq⟩
        have hF_gt := (D.BR_sub_int_strip p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw))).1
        rw [hwEq, x.2] at hF_gt; exact lt_irrefl a hF_gt
      have hball_open : IsOpen ((D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2)) := by
        have hsub : Metric.ball (0 : Euc5) (D.R p / 2) ⊆ (D.φ p).target := fun w hw =>
          D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw))
        have hEq : (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) =
            (D.φ p).source ∩ (D.φ p) ⁻¹' Metric.ball (0 : Euc5) (D.R p / 2) := by
          ext w; constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨(D.φ p).map_target (hsub hu), by rw [Set.mem_preimage, (D.φ p).right_inv (hsub hu)]; exact hu⟩
          · rintro ⟨hw, hφw⟩; exact ⟨D.φ p w, hφw, (D.φ p).left_inv hw⟩
        rw [hEq]; exact (D.φ p).continuousOn.isOpen_inter_preimage (D.φ p).open_source Metric.isOpen_ball
      have hEx_cl : IsClosed Ex := isClosed_Icc.inter (hball_open.isClosed_compl.preimage hγ_cont)
      let τ_ex : ℝ := sSup Ex
      have hτex_mem : τ_ex ∈ Ex := hEx_cl.csSup_mem ⟨0, ⟨le_rfl, hτ₁_pos.le⟩, h0_not_in⟩ ⟨τ₁, fun _ h => h.1.2⟩
      have hτex_lt : τ_ex < τ₁ := lt_of_le_of_ne hτex_mem.1.2 fun h => by
        have h' := hτex_mem.2; rw [h, ← hz₁_eq] at h'
        exact h' ⟨z₁, Metric.closedBall_subset_ball (sqrt_eps_div_four_lt_half_R D p) hz₁_cb, rfl⟩
      have hin_ball : ∀ s ∈ Set.Icc τ_ex τ₁, O.Φ_N N s x.1 ∈ (D.φ p).symm ''
          (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := by
        intro s hs
        have hnot0 : O.Φ_N N s x.1 ∉ obsSet D :=
          hav₁ s (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτex_mem.1.1.trans hs.1, hs.2⟩)
        have hmem_cb : O.Φ_N N s x.1 ∈ (D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2) := by
          rcases eq_or_lt_of_le hs.1 with rfl | hlt
          · have hsub : Set.Ioc τ_ex τ₁ ⊆ (fun τ => O.Φ_N N τ x.1) ⁻¹' ((D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2)) :=
              fun τ hτ => by
                have hin' : O.Φ_N N τ x.1 ∈ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
                  by_contra hno
                  exact not_lt.mpr (le_csSup (s := Ex) ⟨τ₁, fun _ h => h.1.2⟩ ⟨⟨hτex_mem.1.1.trans hτ.1.le, hτ.2⟩, hno⟩) hτ.1
                rcases hin' with ⟨w, hw, hwEq⟩; exact ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩
            have hKcl : IsClosed ((D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2)) :=
              ((isCompact_closedBall (0 : Euc5) _).image_of_continuousOn
                ((D.φ p).continuousOn_symm.mono fun w hw => D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hw))).isClosed
            exact closure_minimal hsub (hKcl.preimage hγ_cont) (by rw [closure_Ioc hτex_lt.ne]; exact ⟨le_rfl, hτex_lt.le⟩)
          · have hin' : O.Φ_N N s x.1 ∈ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
              by_contra hno
              exact not_lt.mpr (le_csSup (s := Ex) ⟨τ₁, fun _ h => h.1.2⟩ ⟨⟨hτex_mem.1.1.trans hlt.le, hs.2⟩, hno⟩) hlt
            rcases hin' with ⟨w, hw, hwEq⟩; exact ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩
        rcases hmem_cb with ⟨w, hw, hwEq⟩
        refine ⟨w, ⟨hw, fun h0 => hnot0 ?_⟩, hwEq⟩
        rw [← hwEq, h0]; exact Set.mem_iUnion.mpr ⟨p, 0, Metric.mem_ball_self (Real.sqrt_pos.mpr (by positivity)), rfl⟩
      have hexact := O.morse23_exact_on_segment hF_sm hτex_lt.le
        (fun s hs => (htr₁ s (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτex_mem.1.1.trans hs.1, hs.2⟩)).2.2) hin_ball
      dsimp only at hexact
      have hφ1 : D.φ p (O.Φ_N N τ₁ x.1) = z₁ := by rw [← hz₁_eq, (D.φ p).right_inv hz₁_tgt]
      let u₁ := ((prodEucIso 2 3).symm z₁).1
      let v₁ := ((prodEucIso 2 3).symm z₁).2
      have hnsq1 : ‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 ≤ D.ε p / 4 := by
        have h1 : ‖z₁‖ ^ 2 = ‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 := by
          have := (prodEucIso 2 3).apply_symm_apply z₁; rw [← this, prodEucIso_norm_sq]
        have hny : ‖z₁‖ ≤ Real.sqrt (D.ε p / 4) := mem_closedBall_zero_iff.mp hz₁_cb
        have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ D.ε p / 4 by positivity)
        nlinarith [norm_nonneg z₁, Real.sqrt_nonneg (D.ε p / 4)]
      rcases hin_ball τ_ex ⟨le_rfl, hτex_lt.le⟩ with ⟨z_ex, ⟨hzex_cb, _⟩, hzex_eq⟩
      have hzex_tgt : z_ex ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hzex_cb)
      have hφex : D.φ p (O.Φ_N N τ_ex x.1) = z_ex := by rw [← hzex_eq, (D.φ p).right_inv hzex_tgt]
      have hzex_norm : ‖z_ex‖ = D.R p / 2 := by
        refine le_antisymm (mem_closedBall_zero_iff.mp hzex_cb) ?_
        by_contra hlt; push Not at hlt
        exact hτex_mem.2 ⟨z_ex, Metric.mem_ball.mpr (by rwa [dist_zero_right]), hzex_eq⟩
      have hmono_ex := hexact.2.1 τ_ex ⟨le_rfl, hτex_lt.le⟩ τ₁ ⟨hτex_lt.le, le_rfl⟩ hτex_lt.le
      rw [hφ1, hφex] at hmono_ex
      have hF_ex_lt : F (O.Φ_N N τ_ex x.1) < v - D.ε p := by
        have h1 : ‖z_ex‖ ^ 2 = ‖((prodEucIso 2 3).symm z_ex).1‖ ^ 2 + ‖((prodEucIso 2 3).symm z_ex).2‖ ^ 2 := by
          have hiso : prodEucIso 2 3 (((prodEucIso 2 3).symm z_ex).1, ((prodEucIso 2 3).symm z_ex).2) = z_ex :=
            (prodEucIso 2 3).apply_symm_apply z_ex
          conv_lhs => rw [← hiso]
          rw [prodEucIso_norm_sq]
        have hq := D.φ_quad p z_ex hzex_tgt
        rw [hzex_eq] at hq
        have hiso := (prodEucIso 2 3).apply_symm_apply z_ex
        rw [← hiso, morseQuad_prodEucIso_23] at hq
        unfold morseModel at hq
        rw [hzex_norm] at h1
        nlinarith [sq_nonneg ‖u₁‖]
      have hF1_gt : v - D.ε p < F (O.Φ_N N τ₁ x.1) := by
        have hq := D.φ_quad p z₁ hz₁_tgt; rw [hz₁_eq] at hq
        have hiso := (prodEucIso 2 3).apply_symm_apply z₁
        rw [← hiso, morseQuad_prodEucIso_23] at hq; unfold morseModel at hq
        linarith [sq_nonneg ‖v₁‖]
      have hF_ex_val := (htr₁ τ_ex (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτex_mem.1.1, hτex_lt.le⟩)).2.1
      have hF1_val := (htr₁ τ₁ (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτ₁_pos.le, le_rfl⟩)).2.1
      let τs : ℝ := (v - D.ε p) - a
      have hτs_Icc : τs ∈ Set.Icc τ_ex τ₁ := ⟨by rw [x.2] at hF_ex_val; dsimp only [τs]; linarith,
        by rw [x.2] at hF1_val; dsimp only [τs]; linarith⟩
      rcases hin_ball τs hτs_Icc with ⟨z_s, ⟨hzs_cb, _⟩, hzs_eq⟩
      have hzs_tgt : z_s ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hzs_cb)
      have hφs : D.φ p (O.Φ_N N τs x.1) = z_s := by rw [← hzs_eq, (D.φ p).right_inv hzs_tgt]
      let u_s := ((prodEucIso 2 3).symm z_s).1
      let v_s := ((prodEucIso 2 3).symm z_s).2
      have hmod_s : morseModel 2 3 (u_s, v_s) = -D.ε p := by
        have hFs := (htr₁ τs (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτex_mem.1.1.trans hτs_Icc.1, hτs_Icc.2⟩)).2.1
        rw [x.2] at hFs
        have hq := D.φ_quad p z_s hzs_tgt; rw [hzs_eq, hFs] at hq
        have hiso := (prodEucIso 2 3).apply_symm_apply z_s
        rw [← hiso, morseQuad_prodEucIso_23] at hq
        dsimp only [τs] at hq; linarith
      have hv_s_lt : ‖v_s‖ ^ 2 < D.ε p := by
        have hms := hexact.2.1 τs hτs_Icc τ₁ ⟨hτex_lt.le, le_rfl⟩ hτs_Icc.2
        rw [hφ1, hφs] at hms; linarith [sq_nonneg ‖u₁‖]
      have hst_s : (u_s, v_s) ∈ StdHandle23 (D.ε p) := ⟨hmod_s.ge, hv_s_lt.le⟩
      let qH : ModelH2 := stdHandle23HomeoModelH2Cap hε ⟨(u_s, v_s), hst_s⟩
      have hqH_att : qH.1 ∈ ModelA2 := (stdHandle23HomeoModelH2Cap_attach hε _).mpr hmod_s
      have hqH_notB : qH.1 ∉ ModelBelt2 := by rw [stdHandle23HomeoModelH2Cap_belt hε]; linarith
      let qA : ModelA2 := ⟨qH.1, hqH_att⟩
      have hx_eq_att : x = attach2Map p qA := by
        apply Subtype.ext
        have hraw_eq : rawAttachPt D p qA = O.Φ_N N τs x.1 := by
          have hleft : ((stdHandle23HomeoModelH2Cap hε).symm qH).1 = (u_s, v_s) :=
            congrArg Subtype.val ((stdHandle23HomeoModelH2Cap hε).symm_apply_apply _)
          rw [← hzs_eq]; unfold rawAttachPt; rw [hleft, (prodEucIso 2 3).apply_symm_apply z_s]
        have hzr_s : r_sm (rawAttachPt D p qA) < slabCut (2 * (N + 1) + 2) := by
          rw [hraw_eq]
          have h1 := (htr₁ τs (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτex_mem.1.1.trans hτs_Icc.1, hτs_Icc.2⟩)).1
          exact lt_trans h1 (hslab_mono (by omega))
        have hxr_big : r_sm x.1 < slabCut (2 * (N + 1) + 2) := lt_trans hxr (hslab_mono (by omega))
        have hagree := O.agree_N N (N + 1) x.1 τ₁ hxr hxr_big (by rw [x.2]) (by rw [x.2]; linarith)
          (by rw [x.2]; linarith [hτ₁_mem.1.1]) (by rw [x.2]; linarith [hτ₁_mem.1.2]) hav₁
        have hraw_eq1 : rawAttachPt D p qA = O.Φ_N (N + 1) τs x.1 :=
          hraw_eq.trans (hagree τs (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτex_mem.1.1.trans hτs_Icc.1, hτs_Icc.2⟩))
        have hav_bwd : ∀ s ∈ Set.uIcc 0 (a - (v - D.ε p)),
            O.Φ_N (N + 1) s (rawAttachPt D p qA) ∉ obsSet D := fun s hs => by
          have hτs_neg : a - (v - D.ε p) = -τs := by dsimp only [τs]; ring
          rw [hτs_neg, Set.uIcc_of_ge (by linarith [hτex_mem.1.1, hτs_Icc.1])] at hs
          rw [hraw_eq1, O.ΦN_add]
          have hmem_u : s + τs ∈ Set.uIcc 0 τ₁ := by
            rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨by linarith [hs.1], by linarith [hs.2, hτs_Icc.2]⟩
          rw [← hagree (s + τs) hmem_u]; exact hav₁ (s + τs) hmem_u
        have hFa_s : F (rawAttachPt D p qA) = v - D.ε p := F_rawAttachPt D p qA
        change x.1 = O.Φ_ext (a - (v - D.ε p)) (rawAttachPt D p qA)
        rw [O.Φ_ext_eq_N (N + 1) (rawAttachPt D p qA) (a - (v - D.ε p)) hzr_s
          (by rw [hFa_s]; have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)
          (by rw [hFa_s]; linarith) (by rw [hFa_s]; linarith) (by rw [hFa_s]; linarith)
          hav_bwd _ Set.right_mem_uIcc,
          hraw_eq1, O.ΦN_add, show a - (v - D.ε p) + τs = 0 by dsimp only [τs]; ring, O.ΦN_zero]
      exact hx_out (Set.mem_iUnion.mpr ⟨p, qA, hqH_notB, hx_eq_att.symm⟩)
    -- Step 3c: Characterization of `O.Φ_N N τ x.1 ∈ rawHandle2 D p` for `τ ∈ [0, b - a]`!
    have hav_all : ∀ s ∈ Set.uIcc 0 (b - a), O.Φ_N N s x.1 ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_le (by linarith)] at hs
      exact fun h => hno_clObs s hs (obsSet_subset_clObsSet D h)
    have htr_all := O.trap_N N x.1 (b - a) hxr (by rw [x.2]) (by rw [x.2]; linarith)
      (by rw [x.2]; linarith) (by rw [x.2]; linarith) hav_all
    refine ⟨hno_clObs, ?_⟩
    intro τ hτ p
    constructor
    · intro hH
      have hε := D.ε_pos p; have hεR := D.ε_le_R p; have hRp := D.R_pos p
      rcases hH with ⟨_, ⟨⟨u₀, v₀⟩, hst0, rfl⟩, hz0_eq⟩
      let z₀ : Euc5 := prodEucIso 2 3 (u₀, v₀)
      have hz0_ball : z₀ ∈ Metric.ball (0 : Euc5) (D.R p / 2) := by
        rw [Metric.mem_ball, dist_zero_right]
        have := stdHandle23_norm_sq_le hε hst0; nlinarith [norm_nonneg z₀]
      have hz0_tgt : z₀ ∈ (D.φ p).target :=
        D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz0_ball))
      let Ex : Set ℝ := {s ∈ Set.Icc 0 τ | O.Φ_N N s x.1 ∉ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2)}
      have h0_not_in : O.Φ_N N 0 x.1 ∉ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
        rw [O.ΦN_zero N]; rintro ⟨w, hw, hwEq⟩
        have hF_gt := (D.BR_sub_int_strip p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw))).1
        rw [hwEq, x.2] at hF_gt; exact lt_irrefl a hF_gt
      have hball_open : IsOpen ((D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2)) := by
        have hsub : Metric.ball (0 : Euc5) (D.R p / 2) ⊆ (D.φ p).target := fun w hw =>
          D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw))
        have hEq : (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) =
            (D.φ p).source ∩ (D.φ p) ⁻¹' Metric.ball (0 : Euc5) (D.R p / 2) := by
          ext w; constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨(D.φ p).map_target (hsub hu), by rw [Set.mem_preimage, (D.φ p).right_inv (hsub hu)]; exact hu⟩
          · rintro ⟨hw, hφw⟩; exact ⟨D.φ p w, hφw, (D.φ p).left_inv hw⟩
        rw [hEq]; exact (D.φ p).continuousOn.isOpen_inter_preimage (D.φ p).open_source Metric.isOpen_ball
      have hEx_cl : IsClosed Ex := isClosed_Icc.inter (hball_open.isClosed_compl.preimage hγ_cont)
      let τ_ex : ℝ := sSup Ex
      have hτex_mem : τ_ex ∈ Ex := hEx_cl.csSup_mem ⟨0, ⟨le_rfl, hτ.1⟩, h0_not_in⟩ ⟨τ, fun _ h => h.1.2⟩
      have hτex_lt : τ_ex < τ := lt_of_le_of_ne hτex_mem.1.2 fun h => by
        have h' := hτex_mem.2; rw [h, ← hz0_eq] at h'; exact h' ⟨z₀, hz0_ball, rfl⟩
      have hin_ball : ∀ s ∈ Set.Icc τ_ex τ, O.Φ_N N s x.1 ∈ (D.φ p).symm ''
          (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := by
        intro s hs
        have hnot0 : O.Φ_N N s x.1 ∉ obsSet D :=
          hav_all s (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτex_mem.1.1.trans hs.1, hs.2.trans hτ.2⟩)
        have hmem_cb : O.Φ_N N s x.1 ∈ (D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2) := by
          rcases eq_or_lt_of_le hs.1 with rfl | hlt
          · have hsub : Set.Ioc τ_ex τ ⊆ (fun s' => O.Φ_N N s' x.1) ⁻¹' ((D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2)) :=
              fun s' hs' => by
                have hin' : O.Φ_N N s' x.1 ∈ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
                  by_contra hno
                  exact not_lt.mpr (le_csSup (s := Ex) ⟨τ, fun _ h => h.1.2⟩ ⟨⟨hτex_mem.1.1.trans hs'.1.le, hs'.2⟩, hno⟩) hs'.1
                rcases hin' with ⟨w, hw, hwEq⟩; exact ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩
            have hKcl : IsClosed ((D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2)) :=
              ((isCompact_closedBall (0 : Euc5) _).image_of_continuousOn
                ((D.φ p).continuousOn_symm.mono fun w hw => D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hw))).isClosed
            exact closure_minimal hsub (hKcl.preimage hγ_cont) (by rw [closure_Ioc hτex_lt.ne]; exact ⟨le_rfl, hτex_lt.le⟩)
          · have hin' : O.Φ_N N s x.1 ∈ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
              by_contra hno
              exact not_lt.mpr (le_csSup (s := Ex) ⟨τ, fun _ h => h.1.2⟩ ⟨⟨hτex_mem.1.1.trans hlt.le, hs.2⟩, hno⟩) hlt
            rcases hin' with ⟨w, hw, hwEq⟩; exact ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩
        rcases hmem_cb with ⟨w, hw, hwEq⟩
        refine ⟨w, ⟨hw, fun h0 => hnot0 ?_⟩, hwEq⟩
        rw [← hwEq, h0]; exact Set.mem_iUnion.mpr ⟨p, 0, Metric.mem_ball_self (Real.sqrt_pos.mpr (by positivity)), rfl⟩
      have hexact := O.morse23_exact_on_segment hF_sm hτex_lt.le
        (fun s hs => (htr_all s (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτex_mem.1.1.trans hs.1, hs.2.trans hτ.2⟩)).2.2) hin_ball
      dsimp only at hexact
      have hφ0 : D.φ p (O.Φ_N N τ x.1) = z₀ := by rw [← hz0_eq, (D.φ p).right_inv hz0_tgt]
      have hu0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N τ x.1))).1 = u₀ := by
        rw [hφ0]; exact congrArg Prod.fst ((prodEucIso 2 3).symm_apply_apply (u₀, v₀))
      have hv0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N τ x.1))).2 = v₀ := by
        rw [hφ0]; exact congrArg Prod.snd ((prodEucIso 2 3).symm_apply_apply (u₀, v₀))
      rcases hin_ball τ_ex ⟨le_rfl, hτex_lt.le⟩ with ⟨z_ex, ⟨hzex_cb, _⟩, hzex_eq⟩
      have hzex_tgt : z_ex ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hzex_cb)
      have hφex : D.φ p (O.Φ_N N τ_ex x.1) = z_ex := by rw [← hzex_eq, (D.φ p).right_inv hzex_tgt]
      have hzex_norm : ‖z_ex‖ = D.R p / 2 := by
        refine le_antisymm (mem_closedBall_zero_iff.mp hzex_cb) ?_
        by_contra hlt; push Not at hlt
        exact hτex_mem.2 ⟨z_ex, Metric.mem_ball.mpr (by rwa [dist_zero_right]), hzex_eq⟩
      have hmono_ex := hexact.2.1 τ_ex ⟨le_rfl, hτex_lt.le⟩ τ ⟨hτex_lt.le, le_rfl⟩ hτex_lt.le
      rw [hu0_eq, hv0_eq, hφex] at hmono_ex
      have hF_ex_lt : F (O.Φ_N N τ_ex x.1) < v - D.ε p := by
        have h1 : ‖z_ex‖ ^ 2 = ‖((prodEucIso 2 3).symm z_ex).1‖ ^ 2 + ‖((prodEucIso 2 3).symm z_ex).2‖ ^ 2 := by
          have hiso : prodEucIso 2 3 (((prodEucIso 2 3).symm z_ex).1, ((prodEucIso 2 3).symm z_ex).2) = z_ex :=
            (prodEucIso 2 3).apply_symm_apply z_ex
          conv_lhs => rw [← hiso]
          rw [prodEucIso_norm_sq]
        have hq := D.φ_quad p z_ex hzex_tgt; rw [hzex_eq] at hq
        have hiso := (prodEucIso 2 3).apply_symm_apply z_ex
        rw [← hiso, morseQuad_prodEucIso_23] at hq; unfold morseModel at hq
        rw [hzex_norm] at h1; nlinarith [hst0.2]
      have hFτ_ge : v - D.ε p ≤ F (O.Φ_N N τ x.1) := by
        have hq := D.φ_quad p z₀ hz0_tgt; rw [hz0_eq] at hq
        rw [morseQuad_prodEucIso_23] at hq; linarith [hst0.1]
      have hF_ex_val := (htr_all τ_ex (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτex_mem.1.1, hτex_lt.le.trans hτ.2⟩)).2.1
      have hFτ_val := (htr_all τ (by rw [Set.uIcc_of_le (by linarith)]; exact hτ)).2.1
      let τs : ℝ := (v - D.ε p) - a
      have hτs_Icc : τs ∈ Set.Icc τ_ex τ := ⟨by rw [x.2] at hF_ex_val; dsimp only [τs]; linarith,
        by rw [x.2] at hFτ_val; dsimp only [τs]; linarith⟩
      rcases hin_ball τs hτs_Icc with ⟨z_s, ⟨hzs_cb, _⟩, hzs_eq⟩
      have hzs_tgt : z_s ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hzs_cb)
      have hφs : D.φ p (O.Φ_N N τs x.1) = z_s := by rw [← hzs_eq, (D.φ p).right_inv hzs_tgt]
      let u_s := ((prodEucIso 2 3).symm z_s).1
      let v_s := ((prodEucIso 2 3).symm z_s).2
      have hmod_s : morseModel 2 3 (u_s, v_s) = -D.ε p := by
        have hFs := (htr_all τs (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτex_mem.1.1.trans hτs_Icc.1, hτs_Icc.2.trans hτ.2⟩)).2.1
        rw [x.2] at hFs
        have hq := D.φ_quad p z_s hzs_tgt; rw [hzs_eq, hFs] at hq
        have hiso := (prodEucIso 2 3).apply_symm_apply z_s
        rw [← hiso, morseQuad_prodEucIso_23] at hq
        dsimp only [τs] at hq; linarith
      have hv_s_le : ‖v_s‖ ^ 2 ≤ D.ε p := by
        have hms := hexact.2.1 τs hτs_Icc τ ⟨hτex_lt.le, le_rfl⟩ hτs_Icc.2
        rw [hv0_eq, hφs] at hms; exact hms.2.trans hst0.2
      have hst_s : (u_s, v_s) ∈ StdHandle23 (D.ε p) := ⟨hmod_s.ge, hv_s_le⟩
      let qH : ModelH2 := stdHandle23HomeoModelH2Cap hε ⟨(u_s, v_s), hst_s⟩
      have hqH_att : qH.1 ∈ ModelA2 := (stdHandle23HomeoModelH2Cap_attach hε _).mpr hmod_s
      let qA : ModelA2 := ⟨qH.1, hqH_att⟩
      have hx_eq_att : x = attach2Map p qA := by
        apply Subtype.ext
        have hraw_eq : rawAttachPt D p qA = O.Φ_N N τs x.1 := by
          have hleft : ((stdHandle23HomeoModelH2Cap hε).symm qH).1 = (u_s, v_s) :=
            congrArg Subtype.val ((stdHandle23HomeoModelH2Cap hε).symm_apply_apply _)
          rw [← hzs_eq]; unfold rawAttachPt; rw [hleft, (prodEucIso 2 3).apply_symm_apply z_s]
        have hzr_s : r_sm (rawAttachPt D p qA) < slabCut (2 * (N + 1) + 2) := by
          rw [hraw_eq]
          have h1 := (htr_all τs (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτex_mem.1.1.trans hτs_Icc.1, hτs_Icc.2.trans hτ.2⟩)).1
          exact lt_trans h1 (hslab_mono (by omega))
        have hxr_big : r_sm x.1 < slabCut (2 * (N + 1) + 2) := lt_trans hxr (hslab_mono (by omega))
        have hagree := O.agree_N N (N + 1) x.1 (b - a) hxr hxr_big (by rw [x.2]) (by rw [x.2]; linarith)
          (by rw [x.2]; linarith) (by rw [x.2]; linarith) hav_all
        have hraw_eq1 : rawAttachPt D p qA = O.Φ_N (N + 1) τs x.1 :=
          hraw_eq.trans (hagree τs (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτex_mem.1.1.trans hτs_Icc.1, hτs_Icc.2.trans hτ.2⟩))
        have hav_bwd : ∀ s ∈ Set.uIcc 0 (a - (v - D.ε p)),
            O.Φ_N (N + 1) s (rawAttachPt D p qA) ∉ obsSet D := fun s hs => by
          have hτs_neg : a - (v - D.ε p) = -τs := by dsimp only [τs]; ring
          rw [hτs_neg, Set.uIcc_of_ge (by linarith [hτex_mem.1.1, hτs_Icc.1])] at hs
          rw [hraw_eq1, O.ΦN_add]
          have hmem_u : s + τs ∈ Set.uIcc 0 (b - a) := by
            rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hs.1], by linarith [hs.2, hτs_Icc.2, hτ.2]⟩
          rw [← hagree (s + τs) hmem_u]; exact hav_all (s + τs) hmem_u
        have hFa_s : F (rawAttachPt D p qA) = v - D.ε p := F_rawAttachPt D p qA
        change x.1 = O.Φ_ext (a - (v - D.ε p)) (rawAttachPt D p qA)
        rw [O.Φ_ext_eq_N (N + 1) (rawAttachPt D p qA) (a - (v - D.ε p)) hzr_s
          (by rw [hFa_s]; have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)
          (by rw [hFa_s]; linarith) (by rw [hFa_s]; linarith) (by rw [hFa_s]; linarith)
          hav_bwd _ Set.right_mem_uIcc,
          hraw_eq1, O.ΦN_add, show a - (v - D.ε p) + τs = 0 by dsimp only [τs]; ring, O.ΦN_zero]
      have hqH_B : qH.1 ∈ ModelBelt2 := by
        by_contra hnotB
        exact hx_out (Set.mem_iUnion.mpr ⟨p, qA, hnotB, hx_eq_att.symm⟩)
      have hv_s_eq : ‖v_s‖ ^ 2 = D.ε p := (stdHandle23HomeoModelH2Cap_belt hε ⟨(u_s, v_s), hst_s⟩).mp hqH_B
      have hu_s_eq : ‖u_s‖ ^ 2 = 2 * D.ε p := by unfold morseModel at hmod_s; linarith
      have hprod_eq := (hexact.1 τs hτs_Icc).trans (hexact.1 τ ⟨hτex_lt.le, le_rfl⟩).symm
      rw [hφs, hu0_eq, hv0_eq, hu_s_eq, hv_s_eq] at hprod_eq
      have hcorner0 := (stdHandle23_hyperbolic_le hε hst0).2.mp (by linarith)
      have hFτ_eq : F (O.Φ_N N τ x.1) = v - D.ε p := by
        rw [← hz0_eq, D.φ_quad p z₀ hz0_tgt, morseQuad_prodEucIso_23, hcorner0.1]; ring
      exact ⟨qA, hqH_B, hx_eq_att, by rw [x.2] at hFτ_val; linarith⟩
    · rintro ⟨q, hB, rfl, rfl⟩
      let pt := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩
      let z₀ := rawAttachPt D p q
      have hFz0 : F z₀ = v - D.ε p := F_rawAttachPt D p q
      have hz0_H : z₀ ∈ rawHandle2 D p := ⟨_, ⟨pt.1, pt.2, rfl⟩, rfl⟩
      let M : ℕ := max N (D.slabOf p) + 1
      have hzr_z0 : r_sm z₀ < slabCut (2 * M + 2) := by
        rcases rawHandle2_sub_halfBall D p hz0_H with ⟨w, hw, hwEq⟩
        exact lt_trans (hBp_lt_N p z₀ ⟨w, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hw), hwEq⟩)
          (hslab_mono (by omega))
      have hdn := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzr_z0
      have hav_dn : ∀ s ∈ Set.uIcc 0 (a - (v - D.ε p)), O.Φ_N M s z₀ ∉ obsSet D := fun s hs => by
        rw [Set.uIcc_of_ge (by have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)] at hs
        exact fun h => hdn.2.1 s hs (obsSet_subset_clObsSet D h)
      have hx_eq_M : (attach2Map p q).1 = O.Φ_N M (a - (v - D.ε p)) z₀ :=
        O.Φ_ext_eq_N M z₀ (a - (v - D.ε p)) hzr_z0
          (by rw [hFz0]; have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)
          (by rw [hFz0]; linarith [D.ε_pos p]) (by rw [hFz0]; linarith) (by rw [hFz0]; linarith)
          hav_dn (a - (v - D.ε p)) Set.right_mem_uIcc
      have hagree := O.agree_N N M (attach2Map p q).1 (b - a) hxr (lt_trans hxr (hslab_mono (by omega)))
        (by rw [(attach2Map p q).2]) (by rw [(attach2Map p q).2]; linarith)
        (by rw [(attach2Map p q).2]; linarith) (by rw [(attach2Map p q).2]; linarith) hav_all
      rw [hagree ((v - D.ε p) - a) (by rw [Set.uIcc_of_le (by linarith)]; exact hτ), hx_eq_M, O.ΦN_add,
        show (v - D.ε p) - a + (a - (v - D.ε p)) = 0 by ring, O.ΦN_zero]
      exact hz0_H

set_option maxHeartbeats 800000 in
/-- **Unconditional Construction of `Morse2TrajectoriesData5D`**! -/
theorem exists_morse2_trajectories_data_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    (hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x)
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D) :
    Nonempty (Morse2TrajectoriesData5D hF_sm hreg_b D O) := by
  classical
  have hr_cont : Continuous r_sm := hr_sm.continuous
  have hΦN_cont : ∀ N, Continuous (Function.uncurry (O.Φ_N N)) := fun N => (O.ΦN_sm N).continuous
  let M_a := {x : X // F x = a}
  let M_b := {x : X // F x = b}
  have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
  let loTube := traj_loTube hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
  obtain ⟨hloTube_cont, hloTube_inj, hloTube_disj, hloTube_lf⟩ :=
    traj_loTube_props hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
  let beltAnnBuilder := traj_buildBeltAnn hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb hreg_b O
  let attach2Map := traj_attach2Map hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
  obtain ⟨hattach_cont, hattach_inj, hattach_disj, hattach_lf⟩ :=
    traj_attach2Map_props hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
  let belt2Map := traj_belt2Map hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
  have hraw_corner_eq := traj_raw_corner_eq D
  have havoid_down := traj_avoid_down hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
  have havoid_up := traj_avoid_up hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
  let DomA : Set M_a := (⋃ p, attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ
  let DomB : Set M_b := (⋃ p, belt2Map p '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ
  have hloFlow_to_mem : ∀ x : DomA, F (O.Φ_ext (b - a) x.1.1) = b ∧
      (⟨O.Φ_ext (b - a) x.1.1, by
        obtain ⟨N, hN⟩ := hslab_unbdd x.1.1
        have hup := (havoid_up x.1 x.2 N hN).1
        have hav : ∀ τ ∈ Set.uIcc 0 (b - a), O.Φ_N N τ x.1.1 ∉ obsSet D := fun τ hτ => by
          rw [Set.uIcc_of_le (by linarith)] at hτ; exact fun h => hup τ hτ (obsSet_subset_clObsSet D h)
        rw [O.Φ_ext_eq_N N x.1.1 (b - a) hN (by rw [x.1.2]) (by rw [x.1.2]; linarith)
          (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav (b - a) Set.right_mem_uIcc]
        have htr := O.trap_N N x.1.1 (b - a) hN (by rw [x.1.2]) (by rw [x.1.2]; linarith)
          (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav (b - a) Set.right_mem_uIcc
        rw [htr.2.1, x.1.2]; ring⟩ : M_b) ∈ DomB := by
    intro x
    obtain ⟨N, hN⟩ := hslab_unbdd x.1.1
    have hup := havoid_up x.1 x.2 N hN
    have hav_lo : ∀ τ ∈ Set.uIcc 0 (b - a), O.Φ_N N τ x.1.1 ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_le (by linarith)] at hτ; exact fun h => hup.1 τ hτ (obsSet_subset_clObsSet D h)
    have hEqN := O.Φ_ext_eq_N N x.1.1 (b - a) hN (by rw [x.1.2]) (by rw [x.1.2]; linarith)
      (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav_lo (b - a) Set.right_mem_uIcc
    have htr := O.trap_N N x.1.1 (b - a) hN (by rw [x.1.2]) (by rw [x.1.2]; linarith)
      (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav_lo (b - a) Set.right_mem_uIcc
    have hFb : F (O.Φ_ext (b - a) x.1.1) = b := by rw [hEqN, htr.2.1, x.1.2]; ring
    refine ⟨hFb, ?_⟩
    intro hmemB
    rcases Set.mem_iUnion.mp hmemB with ⟨p, q, hnotA, hqEq⟩
    -- At time `τ := F z_q - a ∈ [0, b - a]`, `O.Φ_N M τ x.1.1 = z_q ∈ rawHandle2 D p`, forcing `q ∈ ModelA2`!
    let w_q : Metric.closedBall (0 : Euc 2) 2 := ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1, by
      have h1 := mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.2
      rw [mem_closedBall_zero_iff]; linarith⟩
    let θ_q : unitSphere 3 := ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1,
      (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr q.2⟩
    let z_q := rawTubePt D p w_q θ_q
    have hz_q_H : z_q ∈ rawHandle2 D p := by
      have hsym := stdHandle23HomeoModelH2Cap_symm_belt (D.ε_pos p) q
      exact ⟨_, ⟨_, ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).2, rfl⟩, by
        unfold z_q rawTubePt; rw [← hsym]⟩
    let M : ℕ := max N (D.slabOf p) + 1
    have hzr_q : r_sm z_q < slabCut (2 * M + 2) := by
      rcases rawHandle2_sub_halfBall D p hz_q_H with ⟨u, hu, huEq⟩
      exact lt_trans (hBp_lt_N p z_q ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), huEq⟩)
        (hslab_mono (by omega))
    have hu₀ : ‖Real.sqrt (2 * D.ε p) • w_q.1‖ ^ 2 ≤ 16 * D.ε p := rawTubePt_u_sq_le_16 D p w_q θ_q
    have hup_q := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p hu₀
      (rawTubePt_coord_norm_sq D p w_q θ_q).2.1 hzr_q
    have hFq_bds := rawHandle2_F_bounds D p hz_q_H
    have hFq_ge : a ≤ F z_q := by
      have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith
    have hFq_le : F z_q ≤ b := by
      have := D.ε_le_gap p; have := min_le_right (v - a) (b - v); linarith
    have hav_q : ∀ s ∈ Set.uIcc 0 (b - F z_q), O.Φ_N M s z_q ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_le (by linarith)] at hs; exact fun h => hup_q.2.2.2.2.1 s hs (obsSet_subset_clObsSet D h)
    have hEq_M : O.Φ_N M (b - F z_q) z_q = O.Φ_N M (b - a) x.1.1 := by
      have h1 : (belt2Map p q).1 = O.Φ_ext (b - a) x.1.1 := congrArg Subtype.val hqEq
      change O.Φ_ext (b - F z_q) z_q = O.Φ_ext (b - a) x.1.1 at h1
      rw [O.Φ_ext_eq_N M z_q (b - F z_q) hzr_q hFq_ge hFq_le (by linarith) (by linarith) hav_q _ Set.right_mem_uIcc,
        hEqN, O.agree_N N M x.1.1 (b - a) hN (lt_trans hN (hslab_mono (by omega)))
          (by rw [x.1.2]) (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav_lo
          (b - a) Set.right_mem_uIcc] at h1
      exact h1
    have hhit_q : O.Φ_N M (F z_q - a) x.1.1 = z_q := by
      have h := congrArg (O.Φ_N M (-(b - F z_q))) hEq_M
      simp only [O.ΦN_add, neg_add_cancel, O.ΦN_zero] at h
      have hs : -(b - F z_q) + (b - a) = F z_q - a := by ring
      rw [hs] at h; exact h.symm
    have hup_M := (havoid_up x.1 x.2 M (lt_trans hN (hslab_mono (by omega)))).2 (F z_q - a)
      ⟨by linarith, by linarith⟩ p
    obtain ⟨_, _, _, hτ_eq⟩ := hup_M.mp (hhit_q.symm ▸ hz_q_H)
    have hFq_eq : F z_q = v - D.ε p := by linarith
    have hmod_q : morseModel 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).1 = -D.ε p := by
      have hsym := stdHandle23HomeoModelH2Cap_symm_belt (D.ε_pos p) q
      have h1 : F z_q = v + morseModel 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).1 := by
        unfold z_q rawTubePt; rw [← hsym]
        have hmem : prodEucIso 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).1 ∈ (D.φ p).target := by
          have hsq := stdHandle23_norm_sq_le (D.ε_pos p) ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).2
          exact D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by
            rw [dist_zero_right]; nlinarith [D.ε_le_R p, D.R_pos p, norm_nonneg (prodEucIso 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).1)]))
        rw [D.φ_quad p _ hmem, morseQuad_prodEucIso_23]
      linarith
    have hqA : q.1 ∈ ModelA2 := by
      have h := (stdHandle23HomeoModelH2Cap_attach (D.ε_pos p) ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩)).mpr hmod_q
      rwa [(stdHandle23HomeoModelH2Cap (D.ε_pos p)).apply_symm_apply] at h
    exact hnotA hqA
  have hloFlow_inv_mem : ∀ y : DomB, F (O.Φ_ext (a - b) y.1.1) = a ∧
      (⟨O.Φ_ext (a - b) y.1.1, by
        obtain ⟨N, hN⟩ := hslab_unbdd y.1.1
        have hdn := (havoid_down y.1 y.2 N hN).1
        have hav : ∀ τ ∈ Set.uIcc 0 (a - b), O.Φ_N N τ y.1.1 ∉ obsSet D := fun τ hτ => by
          rw [Set.uIcc_of_ge (by linarith)] at hτ; exact fun h => hdn τ hτ (obsSet_subset_clObsSet D h)
        rw [O.Φ_ext_eq_N N y.1.1 (a - b) hN (by rw [y.1.2]; linarith) (by rw [y.1.2])
          (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav (a - b) Set.right_mem_uIcc]
        have htr := O.trap_N N y.1.1 (a - b) hN (by rw [y.1.2]; linarith) (by rw [y.1.2])
          (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav (a - b) Set.right_mem_uIcc
        rw [htr.2.1, y.1.2]; ring⟩ : M_a) ∈ DomA := by
    intro y
    obtain ⟨N, hN⟩ := hslab_unbdd y.1.1
    have hdn := havoid_down y.1 y.2 N hN
    have hav_hi : ∀ τ ∈ Set.uIcc 0 (a - b), O.Φ_N N τ y.1.1 ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_ge (by linarith)] at hτ; exact fun h => hdn.1 τ hτ (obsSet_subset_clObsSet D h)
    have hEqN := O.Φ_ext_eq_N N y.1.1 (a - b) hN (by rw [y.1.2]; linarith) (by rw [y.1.2])
      (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav_hi (a - b) Set.right_mem_uIcc
    have htr := O.trap_N N y.1.1 (a - b) hN (by rw [y.1.2]; linarith) (by rw [y.1.2])
      (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav_hi (a - b) Set.right_mem_uIcc
    have hFa : F (O.Φ_ext (a - b) y.1.1) = a := by rw [hEqN, htr.2.1, y.1.2]; ring
    refine ⟨hFa, ?_⟩
    intro hmemA
    rcases Set.mem_iUnion.mp hmemA with ⟨p, q, hnotB, hqEq⟩
    let pt := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩
    let z_q := rawAttachPt D p q
    have hz_q_H : z_q ∈ rawHandle2 D p := ⟨_, ⟨pt.1, pt.2, rfl⟩, rfl⟩
    let M : ℕ := max N (D.slabOf p) + 1
    have hzr_q : r_sm z_q < slabCut (2 * M + 2) := by
      rcases rawHandle2_sub_halfBall D p hz_q_H with ⟨u, hu, huEq⟩
      exact lt_trans (hBp_lt_N p z_q ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), huEq⟩)
        (hslab_mono (by omega))
    have hdn_q := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzr_q
    have hFq : F z_q = v - D.ε p := F_rawAttachPt D p q
    have hFq_ge : a ≤ F z_q := by
      have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith
    have hav_q : ∀ s ∈ Set.uIcc 0 (a - (v - D.ε p)), O.Φ_N M s z_q ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge (by linarith)] at hs; exact fun h => hdn_q.2.1 s hs (obsSet_subset_clObsSet D h)
    have hEq_M : O.Φ_N M (a - (v - D.ε p)) z_q = O.Φ_N M (a - b) y.1.1 := by
      have h1 : (attach2Map p q).1 = O.Φ_ext (a - b) y.1.1 := congrArg Subtype.val hqEq
      change O.Φ_ext (a - (v - D.ε p)) z_q = O.Φ_ext (a - b) y.1.1 at h1
      rw [O.Φ_ext_eq_N M z_q _ hzr_q hFq_ge (by rw [hFq]; linarith [D.ε_pos p]) (by rw [hFq]; linarith) (by rw [hFq]; linarith) hav_q _ Set.right_mem_uIcc,
        hEqN, O.agree_N N M y.1.1 (a - b) hN (lt_trans hN (hslab_mono (by omega)))
          (by rw [y.1.2]; linarith) (by rw [y.1.2]) (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav_hi
          (a - b) Set.right_mem_uIcc] at h1
      exact h1
    have hhit_q : O.Φ_N M ((v - D.ε p) - b) y.1.1 = z_q := by
      have h := congrArg (O.Φ_N M (-(a - (v - D.ε p)))) hEq_M
      simp only [O.ΦN_add, neg_add_cancel, O.ΦN_zero] at h
      have hs : -(a - (v - D.ε p)) + (a - b) = (v - D.ε p) - b := by ring
      rw [hs] at h; exact h.symm
    have hdn_M := (havoid_down y.1 y.2 M (lt_trans hN (hslab_mono (by omega)))).2 ((v - D.ε p) - b)
      ⟨by linarith, by linarith [D.ε_pos p]⟩ p
    obtain ⟨qB, hqB_A, hy_eq_qB, _⟩ := hdn_M.mp (hhit_q.symm ▸ hz_q_H)
    -- Now `attach2Map p q = attach2Map p ⟨qB.1, hqB_A⟩`, so by injectivity `q.1 = qB.1 ∈ ModelBelt2`!
    have hEq_att : attach2Map p q = attach2Map p ⟨qB.1, hqB_A⟩ := by
      apply Subtype.ext
      have h1 : (attach2Map p q).1 = O.Φ_N M (a - b) y.1.1 := by
        rw [← hEq_M]
        exact O.Φ_ext_eq_N M z_q _ hzr_q hFq_ge (by rw [hFq]; linarith [D.ε_pos p]) (by rw [hFq]; linarith) (by rw [hFq]; linarith) hav_q _ Set.right_mem_uIcc
      -- Meanwhile flowing `rawAttachPt D p ⟨qB.1, hqB_A⟩` UP to `b` hits `y.1`, and DOWN to `a` hits `O.Φ_N M (a - b) y.1.1`!
      let w_b : Metric.closedBall (0 : Euc 2) 2 := ⟨(modelH2ToDiskCap one_pos ⟨qB.1, qB.2.1⟩).1.1, by
        have h := mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨qB.1, qB.2.1⟩).1.2; rw [mem_closedBall_zero_iff]; linarith⟩
      let θ_b : unitSphere 3 := ⟨(modelH2ToDiskCap one_pos ⟨qB.1, qB.2.1⟩).2.1,
        (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨qB.1, qB.2.1⟩).mpr qB.2⟩
      let z_b := rawAttachPt D p ⟨qB.1, hqB_A⟩
      have hzb_tube : z_b = rawTubePt D p w_b θ_b := hraw_corner_eq p ⟨qB.1, hqB_A⟩ qB.2
      have hFzb : F z_b = v - D.ε p := F_rawAttachPt D p ⟨qB.1, hqB_A⟩
      have hzb_H : z_b ∈ rawHandle2 D p := ⟨_, ⟨_, ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨qB.1, qB.2.1⟩).2, rfl⟩, rfl⟩
      have hzr_b : r_sm z_b < slabCut (2 * M + 2) := by
        rcases rawHandle2_sub_halfBall D p hzb_H with ⟨u, hu, huEq⟩
        exact lt_trans (hBp_lt_N p z_b ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), huEq⟩)
          (hslab_mono (by omega))
      have hup_b := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p
        (rawTubePt_u_sq_le_16 D p w_b θ_b)
        (rawTubePt_coord_norm_sq D p w_b θ_b).2.1 (hzb_tube ▸ hzr_b)
      have hav_up_b : ∀ s ∈ Set.uIcc 0 (b - (v - D.ε p)), O.Φ_N M s z_b ∉ obsSet D := fun s hs => by
        rw [Set.uIcc_of_le (by linarith [D.ε_pos p])] at hs
        rw [hzb_tube]; exact fun h => hup_b.2.2.2.2.1 s (by change s ∈ Set.Icc 0 (b - F (rawTubePt D p w_b θ_b)); rw [← hzb_tube, hFzb]; exact hs) (obsSet_subset_clObsSet D h)
      have hy_eq_Mb : y.1.1 = O.Φ_N M (b - (v - D.ε p)) z_b := by
        have h := congrArg Subtype.val hy_eq_qB
        change y.1.1 = O.Φ_ext (b - F (rawTubePt D p w_b θ_b)) (rawTubePt D p w_b θ_b) at h
        rw [← hzb_tube, hFzb] at h
        rw [h]
        exact O.Φ_ext_eq_N M z_b _ hzr_b (by rw [hFzb]; have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)
          (by rw [hFzb]; linarith [D.ε_pos p]) (by rw [hFzb]; linarith) (by rw [hFzb]; linarith) hav_up_b _ Set.right_mem_uIcc
      have hdn_b := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p ⟨qB.1, hqB_A⟩ hzr_b
      have hav_dn_b : ∀ s ∈ Set.uIcc 0 (a - (v - D.ε p)), O.Φ_N M s z_b ∉ obsSet D := fun s hs => by
        rw [Set.uIcc_of_ge (by have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)] at hs
        exact fun h => hdn_b.2.1 s hs (obsSet_subset_clObsSet D h)
      have h2 : (attach2Map p ⟨qB.1, hqB_A⟩).1 = O.Φ_N M (a - (v - D.ε p)) z_b :=
        O.Φ_ext_eq_N M z_b _ hzr_b (by rw [hFzb]; have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)
          (by rw [hFzb]; linarith [D.ε_pos p]) (by rw [hFzb]; linarith) (by rw [hFzb]; linarith) hav_dn_b _ Set.right_mem_uIcc
      rw [h1, h2, hy_eq_Mb, O.ΦN_add, show a - b + (b - (v - D.ε p)) = a - (v - D.ε p) by ring]
    have hq_eq : q.1 = qB.1 := congrArg Subtype.val (hattach_inj p hEq_att)
    exact hnotB (hq_eq ▸ qB.2)
  let loFlowTo : DomA → DomB := fun x => ⟨⟨O.Φ_ext (b - a) x.1.1, (hloFlow_to_mem x).1⟩, (hloFlow_to_mem x).2⟩
  let loFlowInv : DomB → DomA := fun y => ⟨⟨O.Φ_ext (a - b) y.1.1, (hloFlow_inv_mem y).1⟩, (hloFlow_inv_mem y).2⟩
  have hloFlow_left : ∀ x : DomA, loFlowInv (loFlowTo x) = x := fun x => by
    apply Subtype.ext; apply Subtype.ext
    obtain ⟨N, hN⟩ := hslab_unbdd x.1.1
    have hup := (havoid_up x.1 x.2 N hN).1
    have hav : ∀ τ ∈ Set.uIcc 0 (b - a), O.Φ_N N τ x.1.1 ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_le (by linarith)] at hτ; exact fun h => hup τ hτ (obsSet_subset_clObsSet D h)
    have htr := O.trap_N N x.1.1 (b - a) hN (by rw [x.1.2]) (by rw [x.1.2]; linarith)
      (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav (b - a) Set.right_mem_uIcc
    have hN1 : r_sm (O.Φ_N N (b - a) x.1.1) < slabCut (2 * (N + 1) + 2) := lt_trans htr.1 (hslab_mono (by omega))
    have hagree := O.agree_N N (N + 1) x.1.1 (b - a) hN (lt_trans hN (hslab_mono (by omega)))
      (by rw [x.1.2]) (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav
    have hto_eq : (loFlowTo x).1.1 = O.Φ_N (N + 1) (b - a) x.1.1 := by
      change O.Φ_ext (b - a) x.1.1 = _
      rw [O.Φ_ext_eq_N N x.1.1 (b - a) hN (by rw [x.1.2]) (by rw [x.1.2]; linarith)
        (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav (b - a) Set.right_mem_uIcc]
      exact hagree (b - a) Set.right_mem_uIcc
    have hav_inv : ∀ s ∈ Set.uIcc 0 (a - b), O.Φ_N (N + 1) s (loFlowTo x).1.1 ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge (by linarith)] at hs
      rw [hto_eq, O.ΦN_add]
      have hm : s + (b - a) ∈ Set.uIcc 0 (b - a) := by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [← hagree (s + (b - a)) hm]; exact hav (s + (b - a)) hm
    change O.Φ_ext (a - b) (loFlowTo x).1.1 = x.1.1
    rw [O.Φ_ext_eq_N (N + 1) (loFlowTo x).1.1 (a - b) (by rw [hto_eq, ← hagree (b - a) Set.right_mem_uIcc]; exact hN1)
      (by rw [(loFlowTo x).1.2]; linarith) (by rw [(loFlowTo x).1.2])
      (by rw [(loFlowTo x).1.2]; linarith) (by rw [(loFlowTo x).1.2]; linarith) hav_inv (a - b) Set.right_mem_uIcc,
      hto_eq, O.ΦN_add, show a - b + (b - a) = 0 by ring, O.ΦN_zero]
  have hloFlow_right : ∀ y : DomB, loFlowTo (loFlowInv y) = y := fun y => by
    apply Subtype.ext; apply Subtype.ext
    obtain ⟨N, hN⟩ := hslab_unbdd y.1.1
    have hdn := (havoid_down y.1 y.2 N hN).1
    have hav : ∀ τ ∈ Set.uIcc 0 (a - b), O.Φ_N N τ y.1.1 ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_ge (by linarith)] at hτ; exact fun h => hdn τ hτ (obsSet_subset_clObsSet D h)
    have htr := O.trap_N N y.1.1 (a - b) hN (by rw [y.1.2]; linarith) (by rw [y.1.2])
      (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav (a - b) Set.right_mem_uIcc
    have hN1 : r_sm (O.Φ_N N (a - b) y.1.1) < slabCut (2 * (N + 1) + 2) := lt_trans htr.1 (hslab_mono (by omega))
    have hagree := O.agree_N N (N + 1) y.1.1 (a - b) hN (lt_trans hN (hslab_mono (by omega)))
      (by rw [y.1.2]; linarith) (by rw [y.1.2]) (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav
    have hinv_eq : (loFlowInv y).1.1 = O.Φ_N (N + 1) (a - b) y.1.1 := by
      change O.Φ_ext (a - b) y.1.1 = _
      rw [O.Φ_ext_eq_N N y.1.1 (a - b) hN (by rw [y.1.2]; linarith) (by rw [y.1.2])
        (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav (a - b) Set.right_mem_uIcc]
      exact hagree (a - b) Set.right_mem_uIcc
    have hav_to : ∀ s ∈ Set.uIcc 0 (b - a), O.Φ_N (N + 1) s (loFlowInv y).1.1 ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_le (by linarith)] at hs
      rw [hinv_eq, O.ΦN_add]
      have hm : s + (a - b) ∈ Set.uIcc 0 (a - b) := by rw [Set.uIcc_of_ge (by linarith)]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [← hagree (s + (a - b)) hm]; exact hav (s + (a - b)) hm
    change O.Φ_ext (b - a) (loFlowInv y).1.1 = y.1.1
    rw [O.Φ_ext_eq_N (N + 1) (loFlowInv y).1.1 (b - a) (by rw [hinv_eq, ← hagree (a - b) Set.right_mem_uIcc]; exact hN1)
      (by rw [(loFlowInv y).1.2]) (by rw [(loFlowInv y).1.2]; linarith)
      (by rw [(loFlowInv y).1.2]; linarith) (by rw [(loFlowInv y).1.2]; linarith) hav_to (b - a) Set.right_mem_uIcc,
      hinv_eq, O.ΦN_add, show b - a + (a - b) = 0 by ring, O.ΦN_zero]
  have hloFlow_cont : Continuous loFlowTo := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨N, hN⟩ := hslab_unbdd x₀.1.1
    have hO_open : IsOpen {x : DomA | r_sm x.1.1 < slabCut (2 * N + 2)} :=
      isOpen_lt (hr_cont.comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    have hev : (fun x : DomA => O.Φ_ext (b - a) x.1.1) =ᶠ[𝓝 x₀] fun x : DomA => O.Φ_N N (b - a) x.1.1 := by
      filter_upwards [hO_open.mem_nhds hN] with x hx
      have hup := (havoid_up x.1 x.2 N hx).1
      have hav : ∀ τ ∈ Set.uIcc 0 (b - a), O.Φ_N N τ x.1.1 ∉ obsSet D := fun τ hτ => by
        rw [Set.uIcc_of_le (by linarith)] at hτ; exact fun h => hup τ hτ (obsSet_subset_clObsSet D h)
      exact O.Φ_ext_eq_N N x.1.1 (b - a) hx (by rw [x.1.2]) (by rw [x.1.2]; linarith)
        (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav (b - a) Set.right_mem_uIcc
    exact (((hΦN_cont N).comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val))).continuousAt).congr hev.symm
  have hloFlow_inv_cont : Continuous loFlowInv := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    rw [continuous_iff_continuousAt]
    intro y₀
    obtain ⟨N, hN⟩ := hslab_unbdd y₀.1.1
    have hO_open : IsOpen {y : DomB | r_sm y.1.1 < slabCut (2 * N + 2)} :=
      isOpen_lt (hr_cont.comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    have hev : (fun y : DomB => O.Φ_ext (a - b) y.1.1) =ᶠ[𝓝 y₀] fun y : DomB => O.Φ_N N (a - b) y.1.1 := by
      filter_upwards [hO_open.mem_nhds hN] with y hy
      have hdn := (havoid_down y.1 y.2 N hy).1
      have hav : ∀ τ ∈ Set.uIcc 0 (a - b), O.Φ_N N τ y.1.1 ∉ obsSet D := fun τ hτ => by
        rw [Set.uIcc_of_ge (by linarith)] at hτ; exact fun h => hdn τ hτ (obsSet_subset_clObsSet D h)
      exact O.Φ_ext_eq_N N y.1.1 (a - b) hy (by rw [y.1.2]; linarith) (by rw [y.1.2])
        (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav (a - b) Set.right_mem_uIcc
    exact (((hΦN_cont N).comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val))).continuousAt).congr hev.symm
  let loFlow : DomA ≃ₜ DomB :=
    { toFun := loFlowTo
      invFun := loFlowInv
      left_inv := hloFlow_left
      right_inv := hloFlow_right
      continuous_toFun := hloFlow_cont
      continuous_invFun := hloFlow_inv_cont }
  have hloFlow_corner : ∀ p (q : ModelA2) (hB : q.1 ∈ ModelBelt2) (hm : attach2Map p q ∈ DomA),
      (loFlow ⟨attach2Map p q, hm⟩).1 = belt2Map p ⟨q.1, hB⟩ := by
    intro p q hB hm
    apply Subtype.ext
    let z₀ := rawAttachPt D p q
    let w_q : Metric.closedBall (0 : Euc 2) 2 := ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1, by
      have h1 := mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.2
      rw [mem_closedBall_zero_iff]; linarith⟩
    let θ_q : unitSphere 3 := ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1,
      (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr hB⟩
    have hz0_tube : z₀ = rawTubePt D p w_q θ_q := hraw_corner_eq p q hB
    have hFz0 : F z₀ = v - D.ε p := F_rawAttachPt D p q
    obtain ⟨Nx, hNx⟩ := hslab_unbdd (attach2Map p q).1
    let M : ℕ := max Nx (D.slabOf p) + 1
    have hzr0 : r_sm z₀ < slabCut (2 * M + 2) := by
      have hz0_H : z₀ ∈ rawHandle2 D p := ⟨_, ⟨_, ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).2, rfl⟩, rfl⟩
      rcases rawHandle2_sub_halfBall D p hz0_H with ⟨u, hu, huEq⟩
      exact lt_trans (hBp_lt_N p z₀ ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), huEq⟩)
        (hslab_mono (by omega))
    have hup_x := (havoid_up (attach2Map p q) hm M (lt_trans hNx (hslab_mono (by omega)))).1
    have hav_x : ∀ τ ∈ Set.uIcc 0 (b - a), O.Φ_N M τ (attach2Map p q).1 ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_le (by linarith)] at hτ; exact fun h => hup_x τ hτ (obsSet_subset_clObsSet D h)
    have hup_z := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p
      (rawTubePt_u_sq_le_16 D p w_q θ_q)
      (rawTubePt_coord_norm_sq D p w_q θ_q).2.1 (hz0_tube ▸ hzr0)
    have hav_z_up : ∀ s ∈ Set.uIcc 0 (b - (v - D.ε p)), O.Φ_N M s z₀ ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_le (by linarith [D.ε_pos p])] at hs
      rw [hz0_tube]; exact fun h => hup_z.2.2.2.2.1 s (by change s ∈ Set.Icc 0 (b - F (rawTubePt D p w_q θ_q)); rw [← hz0_tube, hFz0]; exact hs) (obsSet_subset_clObsSet D h)
    have hdn_z := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzr0
    have hav_z_dn : ∀ s ∈ Set.uIcc 0 (a - (v - D.ε p)), O.Φ_N M s z₀ ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge (by have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)] at hs
      exact fun h => hdn_z.2.1 s hs (obsSet_subset_clObsSet D h)
    have hFz0_ge : a ≤ F z₀ := by
      rw [hFz0]; have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith
    change O.Φ_ext (b - a) (attach2Map p q).1 = O.Φ_ext (b - F (rawTubePt D p w_q θ_q)) (rawTubePt D p w_q θ_q)
    rw [← hz0_tube, hFz0,
      O.Φ_ext_eq_N M (attach2Map p q).1 (b - a) (lt_trans hNx (hslab_mono (by omega)))
        (by rw [(attach2Map p q).2]) (by rw [(attach2Map p q).2]; linarith)
        (by rw [(attach2Map p q).2]; linarith) (by rw [(attach2Map p q).2]; linarith) hav_x (b - a) Set.right_mem_uIcc,
      O.Φ_ext_eq_N M z₀ (b - (v - D.ε p)) hzr0 hFz0_ge (by rw [hFz0]; linarith [D.ε_pos p])
        (by rw [hFz0]; linarith) (by rw [hFz0]; linarith) hav_z_up _ Set.right_mem_uIcc]
    have hxM : (attach2Map p q).1 = O.Φ_N M (a - (v - D.ε p)) z₀ :=
      O.Φ_ext_eq_N M z₀ (a - (v - D.ε p)) hzr0 hFz0_ge (by rw [hFz0]; linarith [D.ε_pos p])
        (by rw [hFz0]; linarith) (by rw [hFz0]; linarith) hav_z_dn _ Set.right_mem_uIcc
    rw [hxM, O.ΦN_add, show b - a + (a - (v - D.ε p)) = b - (v - D.ε p) by ring]
  exact ⟨{
    loTube := loTube
    loTube_val := fun _ _ _ => rfl
    continuous_loTube := hloTube_cont
    injective_loTube := hloTube_inj
    disjoint_loTube := hloTube_disj
    locallyFinite_loTube := hloTube_lf
    beltAnn := fun p => (beltAnnBuilder p).1
    loTube_eq_beltAnn := fun p w θ => (beltAnnBuilder p).2.1 w θ
    beltAnn_bijective_fderiv := fun p θ => (beltAnnBuilder p).2.2 θ
    attach2Map := attach2Map
    attach2Map_val := fun _ _ => rfl
    continuous_attach2Map := hattach_cont
    injective_attach2Map := hattach_inj
    disjoint_attach2Map := hattach_disj
    locallyFinite_attach2Map := hattach_lf
    belt2Map := belt2Map
    belt2Map_eq_loTube := fun _ _ => rfl
    avoid_down_not_intBelt := havoid_down
    avoid_up_not_intAttach := havoid_up
    loFlow := loFlow
    loFlow_val := fun _ => rfl
    loFlow_symm_val := fun _ => rfl
    loFlow_corner := hloFlow_corner }⟩

end BeltSpheresAndExteriorFlow5D

section Pure2HandleLayer5D

/-- The chimney map follows `(stdHandle23HomeoDisk hε).symm` inside `rawHandle2 D p` (`‖Y'‖ ≤ 1`) and flowing vertically up
along `O.Φ_ext` from `rawTubePt` to `M_b` for `1 ≤ ‖Y'‖ ≤ 2`. -/
private def chimneyPoint
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v : ℝ} (b : ℝ)
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D)
    (p : CritInStrip5D F a b)
    (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2) : X :=
  if hY : ‖Y'.1‖ ≤ 1 then
    (D.φ p).symm (prodEucIso 2 3
      (Real.sqrt (D.ε p * (‖Y'.1‖ ^ 2 + 1)) • X'.1, Real.sqrt (D.ε p) • Y'.1))
  else
    let θ' : unitSphere 3 := ⟨(1 / ‖Y'.1‖) • Y'.1, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs]
      have hpos : 0 < ‖Y'.1‖ := by linarith [not_le.mp hY]
      rw [abs_of_pos (div_pos one_pos hpos), one_div, inv_mul_cancel₀ hpos.ne']⟩
    let w' : Metric.closedBall (0 : Euc 2) 2 := ⟨X'.1, by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖X'.1‖ ≤ 1 := mem_closedBall_zero_iff.mp X'.2
      linarith⟩
    let z := rawTubePt D p w' θ'
    O.Φ_ext ((‖Y'.1‖ - 1) * (b - F z)) z

private lemma chimneyPoint_of_le_one
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b)
    (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2) (hY : ‖Y'.1‖ ≤ 1) :
    chimneyPoint b D O p X' Y' =
      (D.φ p).symm (prodEucIso 2 3 ((stdHandle23HomeoDisk (D.ε_pos p)).symm
        (X', ⟨Y'.1, mem_closedBall_zero_iff.mpr hY⟩)).1) := by
  unfold chimneyPoint; rw [dite_eq_left hY]; rfl

private lemma chimneyPoint_mem_rawHandle2_of_le_one
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b)
    (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2) (hY : ‖Y'.1‖ ≤ 1) :
    chimneyPoint b D O p X' Y' ∈ rawHandle2 D p := by
  rw [chimneyPoint_of_le_one D O p X' Y' hY]
  exact ⟨_, ⟨_, ((stdHandle23HomeoDisk (D.ε_pos p)).symm (X', ⟨Y'.1, mem_closedBall_zero_iff.mpr hY⟩)).2, rfl⟩, rfl⟩

private lemma chimneyPoint_eq_rawTubePt_of_norm_eq_one
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b)
    (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2) (hY : ‖Y'.1‖ = 1) :
    chimneyPoint b D O p X' Y' =
      rawTubePt D p ⟨X'.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X'.2])⟩
        ⟨Y'.1, mem_sphere_zero_iff_norm.mpr hY⟩ := by
  unfold chimneyPoint rawTubePt
  rw [dite_eq_left hY.le]
  congr 1; congr 1; apply Prod.ext
  · change Real.sqrt (D.ε p * (‖Y'.1‖ ^ 2 + 1)) • X'.1 = Real.sqrt (2 * D.ε p) • X'.1
    rw [hY]; norm_num; rw [mul_comm]
  · rfl

private lemma chimneyPoint_eq_Φ_N_of_ge_one
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b)
    (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2) (hY : 1 ≤ ‖Y'.1‖)
    {N : ℕ} (hNp : D.slabOf p ≤ 2 * N + 2) :
    let θ' : unitSphere 3 := ⟨(1 / ‖Y'.1‖) • Y'.1, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs]
      have hpos : 0 < ‖Y'.1‖ := by linarith
      rw [abs_of_pos (div_pos one_pos hpos), one_div, inv_mul_cancel₀ hpos.ne']⟩
    let w' : Metric.closedBall (0 : Euc 2) 2 :=
      ⟨X'.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X'.2])⟩
    let z := rawTubePt D p w' θ'
    let τ := (‖Y'.1‖ - 1) * (b - F z)
    chimneyPoint b D O p X' Y' = O.Φ_N N τ z ∧
    F (chimneyPoint b D O p X' Y') = F z + τ ∧
    0 ≤ τ ∧ τ ≤ b - F z ∧
    r_sm z < slabCut (2 * N + 2) ∧
    (∀ s ∈ Set.Icc 0 (b - F z), O.Φ_N N s z ∉ clObsSet D) := by
  intro θ' w' z τ
  have hY2 : ‖Y'.1‖ ≤ 2 := mem_closedBall_zero_iff.mp Y'.2
  have hFz_Icc := F_rawTubePt_mem_Icc D p w' θ'
  have hτ_nn : 0 ≤ τ := mul_nonneg (by linarith) (by linarith [hFz_Icc.2])
  have hτ_le : τ ≤ b - F z := by
    have h1 : ‖Y'.1‖ - 1 ≤ 1 := by linarith
    nlinarith [hFz_Icc.2]
  have hz_slab : z ∈ wallFreeSlabOn r_sm slabCut δ_wall (D.slabOf p) :=
    D.BR_sub_slab p ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
      (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w' θ')), rfl⟩
  have hzr : r_sm z < slabCut (2 * N + 2) :=
    lt_of_lt_of_le (wallFreeSlabOn_lt_slabCut hδ_pos hz_slab) (hslab_mono.monotone hNp)
  have hup := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p
    (rawTubePt_u_sq_le_16 D p w' θ') (rawTubePt_coord_norm_sq D p w' θ').2.1 hzr
  have hav_cl : ∀ s ∈ Set.Icc 0 (b - F z), O.Φ_N N s z ∉ clObsSet D := hup.2.2.2.2.1
  have hav_obs : ∀ s ∈ Set.uIcc 0 τ, O.Φ_N N s z ∉ obsSet D := fun s hs => by
    rw [Set.uIcc_of_le hτ_nn] at hs
    exact fun h => hav_cl s ⟨hs.1, hs.2.trans hτ_le⟩ (obsSet_subset_clObsSet D h)
  have htr := O.trap_N N z τ hzr hFz_Icc.1 hFz_Icc.2 (by linarith) (by linarith) hav_obs τ
    (by rw [Set.uIcc_of_le hτ_nn]; exact ⟨hτ_nn, le_rfl⟩)
  have hEq : chimneyPoint b D O p X' Y' = O.Φ_N N τ z := by
    by_cases h1 : ‖Y'.1‖ = 1
    · have hτ0 : τ = 0 := by dsimp only [τ]; rw [h1]; ring
      rw [hτ0, O.ΦN_zero, chimneyPoint_eq_rawTubePt_of_norm_eq_one D O p X' Y' h1]
      congr 1; apply Subtype.ext; dsimp only [θ']; rw [h1]; simp
    · have hgt : 1 < ‖Y'.1‖ := lt_of_le_of_ne hY (Ne.symm h1)
      have hch : chimneyPoint b D O p X' Y' = O.Φ_ext τ z := by
        unfold chimneyPoint; rw [dite_eq_right (not_le.mpr hgt)]
      rw [hch]
      exact O.Φ_ext_eq_N N z τ hzr hFz_Icc.1 hFz_Icc.2 (by linarith) (by linarith) hav_obs τ
        (by rw [Set.uIcc_of_le hτ_nn]; exact ⟨hτ_nn, le_rfl⟩)
  exact ⟨hEq, by rw [hEq]; exact htr.2.1, hτ_nn, hτ_le, hzr, hav_cl⟩

private lemma chimneyPoint_F_mem_Icc
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b)
    (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2) :
    a ≤ F (chimneyPoint b D O p X' Y') ∧ F (chimneyPoint b D O p X' Y') ≤ b := by
  by_cases hY : ‖Y'.1‖ ≤ 1
  · have hm := rawHandle2_F_bounds D p (chimneyPoint_mem_rawHandle2_of_le_one D O p X' Y' hY)
    have hε1 : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
    have hε2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
    exact ⟨by linarith [D.ε_pos p], by linarith [D.ε_pos p]⟩
  · push Not at hY
    have hspec := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
      O p X' Y' hY.le (N := D.slabOf p) (by omega)
    have hFz := F_rawTubePt_mem_Icc D p
      ⟨X'.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X'.2])⟩
      ⟨(1 / ‖Y'.1‖) • Y'.1, by
        rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
    rw [hspec.2.1]
    exact ⟨by linarith [hFz.1, hspec.2.2.1], by linarith [hspec.2.2.2.1]⟩

private lemma continuous_chimneyPoint
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b) :
    Continuous (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 =>
      chimneyPoint b D O p q.1 q.2) := by
  let S₁ : Set (unitDisk 2 × Metric.closedBall (0 : Euc 3) 2) := {q | ‖q.2.1‖ ≤ 1}
  let S₂ : Set (unitDisk 2 × Metric.closedBall (0 : Euc 3) 2) := {q | 1 ≤ ‖q.2.1‖}
  have hS₁ : IsClosed S₁ := isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
  have hS₂ : IsClosed S₂ := isClosed_le continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
  have hcov : S₁ ∪ S₂ = Set.univ := by ext q; simp [S₁, S₂]; exact le_total _ _
  have hc₁ : ContinuousOn (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 => chimneyPoint b D O p q.1 q.2) S₁ := by
    let g₁ : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 → Euc5 := fun q =>
      prodEucIso 2 3 (Real.sqrt (D.ε p * (‖q.2.1‖ ^ 2 + 1)) • q.1.1, Real.sqrt (D.ε p) • q.2.1)
    have hg₁_cont : Continuous g₁ := by
      refine (prodEucIso 2 3).continuous.comp (Continuous.prodMk ?_ ?_)
      · exact (Real.continuous_sqrt.comp (continuous_const.mul
          (((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).pow 2).add continuous_const))).smul
          (continuous_subtype_val.comp continuous_fst)
      · exact (continuous_subtype_val.comp continuous_snd).const_smul (Real.sqrt (D.ε p))
    have hg₁_tgt : Set.MapsTo g₁ S₁ (D.φ p).target := fun q hq => by
      have hmem : (Real.sqrt (D.ε p * (‖q.2.1‖ ^ 2 + 1)) • q.1.1, Real.sqrt (D.ε p) • q.2.1) ∈ StdHandle23 (D.ε p) :=
        ((stdHandle23HomeoDisk (D.ε_pos p)).symm (q.1, ⟨q.2.1, mem_closedBall_zero_iff.mpr hq⟩)).2
      have hsq := stdHandle23_norm_sq_le (D.ε_pos p) hmem
      have hεR := D.ε_le_R p; have hRp := D.R_pos p
      exact D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; nlinarith [norm_nonneg (g₁ q)]))
    have hcomp : ContinuousOn (fun q => (D.φ p).symm (g₁ q)) S₁ :=
      (D.φ p).symm.continuousOn.comp hg₁_cont.continuousOn hg₁_tgt
    exact hcomp.congr fun q hq => by unfold chimneyPoint; rw [dite_eq_left (Set.mem_ofPred_eq.mp hq)]
  have hc₂ : ContinuousOn (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 => chimneyPoint b D O p q.1 q.2) S₂ := by
    let N : ℕ := D.slabOf p
    let zFun : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 → X := fun q =>
      (D.φ p).symm (prodEucIso 2 3
        (Real.sqrt (2 * D.ε p) • q.1.1, Real.sqrt (D.ε p) • ((1 / max (1 / 2 : ℝ) ‖q.2.1‖) • q.2.1)))
    have hzFun_cont : ContinuousOn zFun S₂ := by
      let yFun : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 → Euc5 := fun q =>
        prodEucIso 2 3
          (Real.sqrt (2 * D.ε p) • q.1.1, Real.sqrt (D.ε p) • ((1 / max (1 / 2 : ℝ) ‖q.2.1‖) • q.2.1))
      have hy_cont : Continuous yFun := by
        refine (prodEucIso 2 3).continuous.comp (Continuous.prodMk ?_ ?_)
        · exact (continuous_subtype_val.comp continuous_fst).const_smul (Real.sqrt (2 * D.ε p))
        · refine Continuous.const_smul ?_ (Real.sqrt (D.ε p))
          refine (continuous_const.div (continuous_const.max (continuous_norm.comp
            (continuous_subtype_val.comp continuous_snd))) (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 => by
              change max (1 / 2 : ℝ) ‖q.2.1‖ ≠ 0
              have : (1 / 2 : ℝ) ≤ max (1 / 2 : ℝ) ‖q.2.1‖ := le_max_left _ _
              exact ne_of_gt (by linarith))).smul
            (continuous_subtype_val.comp continuous_snd)
      have hy_tgt : Set.MapsTo yFun S₂ (D.φ p).target := fun q hq => by
        have h1 : (1 / 2 : ℝ) ≤ ‖q.2.1‖ := by linarith [Set.mem_ofPred_eq.mp hq]
        have hm : max (1 / 2 : ℝ) ‖q.2.1‖ = ‖q.2.1‖ := max_eq_right h1
        have hpos : 0 < ‖q.2.1‖ := by linarith
        let θ' : unitSphere 3 := ⟨(1 / ‖q.2.1‖) • q.2.1, by
          rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos one_pos hpos), one_div, inv_mul_cancel₀ hpos.ne']⟩
        let w' : Metric.closedBall (0 : Euc 2) 2 :=
          ⟨q.1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp q.1.2])⟩
        have hy_eq : yFun q = prodEucIso 2 3 (Real.sqrt (2 * D.ε p) • w'.1, Real.sqrt (D.ε p) • θ'.1) := by
          dsimp only [yFun, w', θ']; rw [hm]
        rw [hy_eq]
        exact D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
          (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w' θ')))
      exact (D.φ p).symm.continuousOn.comp hy_cont.continuousOn hy_tgt
    let g₂ : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 → X := fun q =>
      O.Φ_N N ((‖q.2.1‖ - 1) * (b - F (zFun q))) (zFun q)
    have hg₂_cont : ContinuousOn g₂ S₂ := by
      have hτ_cont : ContinuousOn (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 =>
          (‖q.2.1‖ - 1) * (b - F (zFun q))) S₂ :=
        (((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).sub continuous_const).continuousOn).mul
          (continuousOn_const.sub (hF_sm.continuous.comp_continuousOn hzFun_cont))
      exact (O.ΦN_sm N).continuous.comp_continuousOn (hτ_cont.prodMk hzFun_cont)
    refine hg₂_cont.congr fun q hq => ?_
    have hspec := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
      O p q.1 q.2 hq (N := N) (by omega)
    have hm : max (1 / 2 : ℝ) ‖q.2.1‖ = ‖q.2.1‖ := max_eq_right (by linarith [Set.mem_ofPred_eq.mp hq])
    have hz_eq : zFun q = rawTubePt D p
        ⟨q.1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp q.1.2])⟩
        ⟨(1 / ‖q.2.1‖) • q.2.1, by
          rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos one_pos (by linarith [Set.mem_ofPred_eq.mp hq])),
            one_div, inv_mul_cancel₀ (by linarith [Set.mem_ofPred_eq.mp hq])]⟩ := by
      dsimp only [zFun, rawTubePt]; rw [hm]
    rw [hspec.1]; dsimp only [g₂]; rw [hz_eq]
  -- Glue on closed cover `S₁ ∪ S₂ = univ`.
  rw [continuous_iff_isClosed]
  intro C hC
  have hpre : (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 => chimneyPoint b D O p q.1 q.2) ⁻¹' C =
      (S₁ ∩ (fun q => chimneyPoint b D O p q.1 q.2) ⁻¹' C) ∪
      (S₂ ∩ (fun q => chimneyPoint b D O p q.1 q.2) ⁻¹' C) := by
    ext q; have hq : q ∈ S₁ ∪ S₂ := hcov.symm ▸ Set.mem_univ q
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage]; rcases hq with h | h <;> tauto
  rw [hpre]
  exact (hc₁.preimage_isClosed_of_isClosed hS₁ hC).union (hc₂.preimage_isClosed_of_isClosed hS₂ hC)

/-- Strictly above `∂_+ rawHandle2 D p` (`1 < ‖Y'‖`), `chimneyPoint` never lands in ANY `rawHandle2 D q`! -/
private lemma chimneyPoint_gt_one_not_rawHandle2
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b)
    (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2) (hY : 1 < ‖Y'.1‖)
    (q : CritInStrip5D F a b) :
    chimneyPoint b D O p X' Y' ∉ rawHandle2 D q := by
  let N : ℕ := D.slabOf p
  have hspec := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
    O p X' Y' hY.le (N := N) (by omega)
  let θ' : unitSphere 3 := ⟨(1 / ‖Y'.1‖) • Y'.1, by
    rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
  let w' : Metric.closedBall (0 : Euc 2) 2 :=
    ⟨X'.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X'.2])⟩
  let z := rawTubePt D p w' θ'
  let τ := (‖Y'.1‖ - 1) * (b - F z)
  have hFz_lt : F z < b := by
    have hFz_eq := F_rawTubePt D p w' θ'
    have h2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
    rw [hFz_eq]; nlinarith [sq_nonneg ‖w'.1‖, D.ε_pos p]
  have hτ_pos : 0 < τ := mul_pos (by linarith) (by linarith)
  have hup := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p
    (rawTubePt_u_sq_le_16 D p w' θ') (rawTubePt_coord_norm_sq D p w' θ').2.1 hspec.2.2.2.2.1
  rw [hspec.1]
  by_cases hqp : q = p
  · subst hqp
    intro hmem
    -- Compare `τ` against `t_hi = (v + 10 * ε) - F z`!
    let t_hi : ℝ := (v + 10 * D.ε q) - F z
    by_cases hle : τ ≤ t_hi
    · -- On `[0, τ] ⊆ [0, t_hi]`, trajectory stays in `openMorseAnnulus D q`, so `‖v'(τ)‖² > ε`!
      have hFz_Icc := F_rawTubePt_mem_Icc D q w' θ'
      have hW_seg : ∀ s ∈ Set.Icc 0 τ, O.Φ_N N s z ∈ O.W_N N := fun s hs =>
        (O.trap_N N z τ hspec.2.2.2.2.1 hFz_Icc.1 hFz_Icc.2 (by linarith) (by linarith [hspec.2.2.2.1])
          (fun r hr => by
            rw [Set.uIcc_of_le hτ_pos.le] at hr
            exact fun h => hspec.2.2.2.2.2 r ⟨hr.1, hr.2.trans hspec.2.2.2.1⟩ (obsSet_subset_clObsSet D h))
          s (by rw [Set.uIcc_of_le hτ_pos.le]; exact hs)).2.2
      have hin_seg : ∀ s ∈ Set.Icc 0 τ,
          O.Φ_N N s z ∈ (D.φ q).symm '' (Metric.closedBall (0 : Euc5) (D.R q / 2) \ {0}) := fun s hs => by
        rcases hup.2.2.1 s ⟨hs.1, hs.2.trans hle⟩ with ⟨y, ⟨hy_b, hy_cl⟩, hy_eq⟩
        refine ⟨y, ⟨Metric.ball_subset_closedBall hy_b, fun h0 => hy_cl ?_⟩, hy_eq⟩
        rw [h0, Metric.mem_closedBall, dist_self]; exact Real.sqrt_nonneg _
      have hex := O.morse23_exact_on_segment hF_sm hτ_pos.le hW_seg hin_seg
      -- At `s = 0`: `u 0 = √(2ε) • w'`, `v 0 = √ε • θ'`, `F z = v - ‖u 0‖² + ε`.
      -- At `s = τ`: `F = F z + τ > F z`, `-‖u τ‖² + ‖v τ‖² > -‖u 0‖² + ‖v 0‖²`, and `‖u τ‖² ≤ ‖u 0‖²`,
      -- wait: `‖v τ‖² = F(τ) - v + ‖u τ‖²`! Actually `‖u τ‖² ‖v τ‖² = ‖u 0‖² ‖v 0‖²` and
      -- `‖v τ‖² - ‖u τ‖² = (‖v 0‖² - ‖u 0‖²) + τ > ‖v 0‖² - ‖u 0‖²`, which STRICTLY forces `‖v τ‖² > ‖v 0‖² = ε`!
      have hy0_tgt : prodEucIso 2 3 (Real.sqrt (2 * D.ε q) • w'.1, Real.sqrt (D.ε q) • θ'.1) ∈ (D.φ q).target :=
        D.cbR_sub_tgt q (Metric.closedBall_subset_closedBall (by linarith [D.R_pos q])
          (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D q w' θ')))
      have h0_val : (prodEucIso 2 3).symm (D.φ q (O.Φ_N N 0 z)) =
          (Real.sqrt (2 * D.ε q) • w'.1, Real.sqrt (D.ε q) • θ'.1) := by
        rw [O.ΦN_zero]; dsimp only [z, rawTubePt]
        rw [(D.φ q).right_inv hy0_tgt, (prodEucIso 2 3).symm_apply_apply]
      have hv0_sq : ‖((prodEucIso 2 3).symm (D.φ q (O.Φ_N N 0 z))).2‖ ^ 2 = D.ε q := by
        rw [h0_val]; exact (rawTubePt_coord_norm_sq D q w' θ').2.1
      have hu0_sq : ‖((prodEucIso 2 3).symm (D.φ q (O.Φ_N N 0 z))).1‖ ^ 2 = 2 * D.ε q * ‖w'.1‖ ^ 2 := by
        rw [h0_val]; exact (rawTubePt_coord_norm_sq D q w' θ').1
      have hprod := hex.1 τ ⟨hτ_pos.le, le_rfl⟩
      dsimp only at hprod
      rw [hv0_sq, hu0_sq] at hprod
      rcases hmem with ⟨_, ⟨pt, hpt, rfl⟩, hpt_eq⟩
      have hpt_tgt : prodEucIso 2 3 pt ∈ (D.φ q).target := by
        have h1 := stdHandle23_norm_sq_le (D.ε_pos q) hpt
        have hεR := D.ε_le_R q; have hRp := D.R_pos q
        exact D.cbR_sub_tgt q (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; nlinarith [norm_nonneg (prodEucIso 2 3 pt)]))
      have hτ_val : (prodEucIso 2 3).symm (D.φ q (O.Φ_N N τ z)) = pt := by
        rw [← hpt_eq, (D.φ q).right_inv hpt_tgt, (prodEucIso 2 3).symm_apply_apply]
      rw [hτ_val] at hprod
      have hF_pt : F (O.Φ_N N τ z) = v - ‖pt.1‖ ^ 2 + ‖pt.2‖ ^ 2 := by
        rw [← hpt_eq, D.φ_quad q _ hpt_tgt, morseQuad_prodEucIso_23]; unfold morseModel; ring
      have hF_τ : F (O.Φ_N N τ z) = F z + τ := by rw [← hspec.1]; exact hspec.2.1
      have hFz_eq := F_rawTubePt D q w' θ'
      have hdiff : ‖pt.2‖ ^ 2 - ‖pt.1‖ ^ 2 = D.ε q - 2 * D.ε q * ‖w'.1‖ ^ 2 + τ := by linarith
      have hv_le : ‖pt.2‖ ^ 2 ≤ D.ε q := hpt.2
      have hv_ge := (hex.2.1 0 ⟨le_rfl, hτ_pos.le⟩ τ ⟨hτ_pos.le, le_rfl⟩ hτ_pos.le).2
      dsimp only at hv_ge
      rw [hv0_sq, hτ_val] at hv_ge
      have hv_eq : ‖pt.2‖ ^ 2 = D.ε q := le_antisymm hv_le hv_ge
      have hu_eq : ‖pt.1‖ ^ 2 = 2 * D.ε q * ‖w'.1‖ ^ 2 - τ := by linarith
      nlinarith [D.ε_pos q]
    · -- `t_hi < τ`: `F = F z + τ > v + 10 ε > v + ε`, impossible in `rawHandle2 D q`!
      push Not at hle
      have hF_le := (rawHandle2_F_bounds D q hmem).2
      have hF_τ : F (O.Φ_N N τ z) = F z + τ := by rw [← hspec.1]; exact hspec.2.1
      have hεp := D.ε_pos q
      linarith
  · -- `q ≠ p`: direct from `up_from_tube_coords_exact.2.2.2.2.2`!
    rintro ⟨_, ⟨pt, hpt, rfl⟩, hEq⟩
    have hu_le : ‖pt.1‖ ^ 2 ≤ 16 * D.ε q := by
      have h1 : -D.ε q ≤ -‖pt.1‖ ^ 2 + ‖pt.2‖ ^ 2 := hpt.1
      have h2 : ‖pt.2‖ ^ 2 ≤ D.ε q := hpt.2
      linarith [D.ε_pos q]
    exact hup.2.2.2.2.2 τ ⟨hτ_pos.le, hspec.2.2.2.1⟩ q hqp pt.1 pt.2 hu_le hpt.2 hEq.symm

/-- Injectivity of `chimneyPoint b D O p` on `unitDisk 2 × closedBall 0 2`! -/
private lemma injective_chimneyPoint
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    {O : ObstacleAvoidingFlow5D D}
    (T : Morse2TrajectoriesData5D hF_sm hreg_b D O)
    (p : CritInStrip5D F a b) :
    Function.Injective (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 =>
      chimneyPoint b D O p q.1 q.2) := by
  rintro ⟨X₁, Y₁⟩ ⟨X₂, Y₂⟩ hEq
  dsimp only at hEq
  by_cases h1 : ‖Y₁.1‖ ≤ 1
  · by_cases h2 : ‖Y₂.1‖ ≤ 1
    · rw [chimneyPoint_of_le_one D O p X₁ Y₁ h1, chimneyPoint_of_le_one D O p X₂ Y₂ h2] at hEq
      have hm1 := ((stdHandle23HomeoDisk (D.ε_pos p)).symm (X₁, ⟨Y₁.1, mem_closedBall_zero_iff.mpr h1⟩)).2
      have hm2 := ((stdHandle23HomeoDisk (D.ε_pos p)).symm (X₂, ⟨Y₂.1, mem_closedBall_zero_iff.mpr h2⟩)).2
      have htgt : ∀ pt ∈ StdHandle23 (D.ε p), prodEucIso 2 3 pt ∈ (D.φ p).target := fun pt hpt => by
        have hsq := stdHandle23_norm_sq_le (D.ε_pos p) hpt
        have hεR := D.ε_le_R p; have hRp := D.R_pos p
        exact D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; nlinarith [norm_nonneg (prodEucIso 2 3 pt)]))
      have hφ := congrArg (D.φ p) hEq
      rw [(D.φ p).right_inv (htgt _ hm1), (D.φ p).right_inv (htgt _ hm2)] at hφ
      have hpt : (stdHandle23HomeoDisk (D.ε_pos p)).symm (X₁, ⟨Y₁.1, mem_closedBall_zero_iff.mpr h1⟩) =
          (stdHandle23HomeoDisk (D.ε_pos p)).symm (X₂, ⟨Y₂.1, mem_closedBall_zero_iff.mpr h2⟩) :=
        Subtype.ext ((prodEucIso 2 3).injective hφ)
      have hpair := (stdHandle23HomeoDisk (D.ε_pos p)).symm.injective hpt
      exact Prod.ext (congrArg (fun z : unitDisk 2 × unitDisk 3 => z.1) hpair)
        (Subtype.ext (congrArg (fun z : unitDisk 2 × unitDisk 3 => z.2.1) hpair))
    · push Not at h2
      exact (chimneyPoint_gt_one_not_rawHandle2 hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
        O p X₂ Y₂ h2 p (hEq ▸ chimneyPoint_mem_rawHandle2_of_le_one D O p X₁ Y₁ h1)).elim
  · push Not at h1
    by_cases h2 : ‖Y₂.1‖ ≤ 1
    · exact (chimneyPoint_gt_one_not_rawHandle2 hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
        O p X₁ Y₁ h1 p (hEq.symm ▸ chimneyPoint_mem_rawHandle2_of_le_one D O p X₂ Y₂ h2)).elim
    · push Not at h2
      -- Both `1 < ‖Y₁‖` and `1 < ‖Y₂‖`: flow forward to `M_b` and use `T.injective_loTube p`!
      let N : ℕ := D.slabOf p
      have hs1 := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
        O p X₁ Y₁ h1.le (N := N) (by omega)
      have hs2 := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
        O p X₂ Y₂ h2.le (N := N) (by omega)
      let θ₁ : unitSphere 3 := ⟨(1 / ‖Y₁.1‖) • Y₁.1, by
        rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
      let θ₂ : unitSphere 3 := ⟨(1 / ‖Y₂.1‖) • Y₂.1, by
        rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
      let w₁ : Metric.closedBall (0 : Euc 2) 2 :=
        ⟨X₁.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X₁.2])⟩
      let w₂ : Metric.closedBall (0 : Euc 2) 2 :=
        ⟨X₂.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X₂.2])⟩
      let z₁ := rawTubePt D p w₁ θ₁
      let z₂ := rawTubePt D p w₂ θ₂
      have hF_eq : F z₁ + (‖Y₁.1‖ - 1) * (b - F z₁) = F z₂ + (‖Y₂.1‖ - 1) * (b - F z₂) := by
        rw [← hs1.2.1, ← hs2.2.1, hEq]
      -- Flow forward by `b - F (chimneyPoint ...)` via `O.Φ_N N` to hit `T.loTube p (w₁, θ₁) = T.loTube p (w₂, θ₂)`!
      let Δ : ℝ := b - F (chimneyPoint b D O p X₁ Y₁)
      have hΔ1 : Δ + (‖Y₁.1‖ - 1) * (b - F z₁) = b - F z₁ := by dsimp only [Δ]; rw [hs1.2.1]; ring
      have hΔ2 : Δ + (‖Y₂.1‖ - 1) * (b - F z₂) = b - F z₂ := by dsimp only [Δ]; rw [hEq, hs2.2.1]; ring
      have htube1 : (T.loTube p (w₁, θ₁)).1 = O.Φ_N N (b - F z₁) z₁ := by
        rw [T.loTube_val p w₁ θ₁]
        have hFz := F_rawTubePt_mem_Icc D p w₁ θ₁
        exact O.Φ_ext_eq_N N z₁ (b - F z₁) hs1.2.2.2.2.1 hFz.1 hFz.2 (by linarith) (by linarith)
          (fun s hs => by rw [Set.uIcc_of_le (by linarith [hFz.2])] at hs; exact fun h => hs1.2.2.2.2.2 s hs (obsSet_subset_clObsSet D h))
          _ Set.right_mem_uIcc
      have htube2 : (T.loTube p (w₂, θ₂)).1 = O.Φ_N N (b - F z₂) z₂ := by
        rw [T.loTube_val p w₂ θ₂]
        have hFz := F_rawTubePt_mem_Icc D p w₂ θ₂
        exact O.Φ_ext_eq_N N z₂ (b - F z₂) hs2.2.2.2.2.1 hFz.1 hFz.2 (by linarith) (by linarith)
          (fun s hs => by rw [Set.uIcc_of_le (by linarith [hFz.2])] at hs; exact fun h => hs2.2.2.2.2.2 s hs (obsSet_subset_clObsSet D h))
          _ Set.right_mem_uIcc
      have htube_eq : T.loTube p (w₁, θ₁) = T.loTube p (w₂, θ₂) := by
        apply Subtype.ext
        rw [htube1, htube2, ← hΔ1, ← hΔ2, ← O.ΦN_add, ← O.ΦN_add, ← hs1.1, ← hs2.1, hEq]
      have hpair := T.injective_loTube p htube_eq
      have hX_eq : X₁ = X₂ := Subtype.ext (congrArg (fun pr => pr.1.1) hpair)
      have hθ_eq : θ₁ = θ₂ := congrArg Prod.snd hpair
      have hw_eq : w₁ = w₂ := congrArg Prod.fst hpair
      have hz_eq : z₁ = z₂ := by
        dsimp only [z₁, z₂]; rw [hw_eq, hθ_eq]
      have hFz_lt : F z₁ < b := by
        have hFz_eq := F_rawTubePt D p w₁ θ₁
        have h2b : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
        rw [hFz_eq]; nlinarith [sq_nonneg ‖w₁.1‖, D.ε_pos p]
      have hnY_eq : ‖Y₁.1‖ = ‖Y₂.1‖ := by
        rw [hz_eq] at hF_eq
        have hpos : 0 < b - F z₂ := by rw [← hz_eq]; linarith
        nlinarith
      have hY_eq : Y₁ = Y₂ := by
        apply Subtype.ext
        have hθv : (1 / ‖Y₁.1‖) • Y₁.1 = (1 / ‖Y₂.1‖) • Y₂.1 := congrArg Subtype.val hθ_eq
        rw [hnY_eq] at hθv
        have hpos : (1 / ‖Y₂.1‖) ≠ 0 := (div_pos one_pos (by linarith)).ne'
        exact smul_right_injective (Euc 3) hpos hθv
      exact Prod.ext hX_eq hY_eq

/-- Pairwise disjointness of `Set.range (chimneyPoint b D O p)` across distinct critical points! -/
private lemma disjoint_chimneyPoint
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    {O : ObstacleAvoidingFlow5D D}
    (T : Morse2TrajectoriesData5D hF_sm hreg_b D O) :
    Pairwise (Disjoint on fun p : CritInStrip5D F a b =>
      Set.range (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 => chimneyPoint b D O p q.1 q.2)) := by
  intro p₁ p₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro x ⟨⟨X₁, Y₁⟩, rfl⟩ ⟨⟨X₂, Y₂⟩, hEq⟩
  dsimp only at hEq
  by_cases h1 : ‖Y₁.1‖ ≤ 1
  · by_cases h2 : ‖Y₂.1‖ ≤ 1
    · have hm1 := rawHandle2_sub_halfBall D p₁ (chimneyPoint_mem_rawHandle2_of_le_one D O p₁ X₁ Y₁ h1)
      have hm2 := rawHandle2_sub_halfBall D p₂ (chimneyPoint_mem_rawHandle2_of_le_one D O p₂ X₂ Y₂ h2)
      rcases hm1 with ⟨u₁, hu₁, hu₁_eq⟩
      rcases hm2 with ⟨u₂, hu₂, hu₂_eq⟩
      exact Set.disjoint_left.mp (D.BR_disj hne)
        ⟨u₁, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p₁]) (Metric.ball_subset_closedBall hu₁), hu₁_eq⟩
        ⟨u₂, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p₂]) (Metric.ball_subset_closedBall hu₂), hu₂_eq.trans hEq⟩
    · push Not at h2
      exact chimneyPoint_gt_one_not_rawHandle2 hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
        O p₂ X₂ Y₂ h2 p₁ (hEq.symm ▸ chimneyPoint_mem_rawHandle2_of_le_one D O p₁ X₁ Y₁ h1)
  · push Not at h1
    by_cases h2 : ‖Y₂.1‖ ≤ 1
    · exact chimneyPoint_gt_one_not_rawHandle2 hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
        O p₁ X₁ Y₁ h1 p₂ (hEq ▸ chimneyPoint_mem_rawHandle2_of_le_one D O p₂ X₂ Y₂ h2)
    · push Not at h2
      let N : ℕ := max (D.slabOf p₁) (D.slabOf p₂)
      have hs1 := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
        O p₁ X₁ Y₁ h1.le (N := N) (by omega)
      have hs2 := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
        O p₂ X₂ Y₂ h2.le (N := N) (by omega)
      let θ₁ : unitSphere 3 := ⟨(1 / ‖Y₁.1‖) • Y₁.1, by
        rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
      let θ₂ : unitSphere 3 := ⟨(1 / ‖Y₂.1‖) • Y₂.1, by
        rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
      let w₁ : Metric.closedBall (0 : Euc 2) 2 :=
        ⟨X₁.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X₁.2])⟩
      let w₂ : Metric.closedBall (0 : Euc 2) 2 :=
        ⟨X₂.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X₂.2])⟩
      let z₁ := rawTubePt D p₁ w₁ θ₁
      let z₂ := rawTubePt D p₂ w₂ θ₂
      let Δ : ℝ := b - F (chimneyPoint b D O p₁ X₁ Y₁)
      have hΔ1 : Δ + (‖Y₁.1‖ - 1) * (b - F z₁) = b - F z₁ := by dsimp only [Δ]; rw [hs1.2.1]; ring
      have hΔ2 : Δ + (‖Y₂.1‖ - 1) * (b - F z₂) = b - F z₂ := by dsimp only [Δ]; rw [← hEq, hs2.2.1]; ring
      have htube1 : (T.loTube p₁ (w₁, θ₁)).1 = O.Φ_N N (b - F z₁) z₁ := by
        rw [T.loTube_val p₁ w₁ θ₁]
        have hFz := F_rawTubePt_mem_Icc D p₁ w₁ θ₁
        exact O.Φ_ext_eq_N N z₁ (b - F z₁) hs1.2.2.2.2.1 hFz.1 hFz.2 (by linarith) (by linarith)
          (fun s hs => by rw [Set.uIcc_of_le (by linarith [hFz.2])] at hs; exact fun h => hs1.2.2.2.2.2 s hs (obsSet_subset_clObsSet D h))
          _ Set.right_mem_uIcc
      have htube2 : (T.loTube p₂ (w₂, θ₂)).1 = O.Φ_N N (b - F z₂) z₂ := by
        rw [T.loTube_val p₂ w₂ θ₂]
        have hFz := F_rawTubePt_mem_Icc D p₂ w₂ θ₂
        exact O.Φ_ext_eq_N N z₂ (b - F z₂) hs2.2.2.2.2.1 hFz.1 hFz.2 (by linarith) (by linarith)
          (fun s hs => by rw [Set.uIcc_of_le (by linarith [hFz.2])] at hs; exact fun h => hs2.2.2.2.2.2 s hs (obsSet_subset_clObsSet D h))
          _ Set.right_mem_uIcc
      have htube_eq : T.loTube p₁ (w₁, θ₁) = T.loTube p₂ (w₂, θ₂) := by
        apply Subtype.ext
        rw [htube1, htube2, ← hΔ1, ← hΔ2, ← O.ΦN_add, ← O.ΦN_add, ← hs1.1, ← hs2.1, hEq]
      exact Set.disjoint_left.mp (T.disjoint_loTube hne) ⟨(w₁, θ₁), rfl⟩ ⟨(w₂, θ₂), htube_eq.symm⟩

/-- Local finiteness of `Set.range (chimneyPoint b D O p)` via backward `O.trap_N`! -/
private lemma locallyFinite_chimneyPoint
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    LocallyFinite (fun p : CritInStrip5D F a b =>
      Set.range (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 => chimneyPoint b D O p q.1 q.2)) := by
  intro x₀
  obtain ⟨M, hM⟩ := hslab_unbdd x₀
  refine ⟨{w : X | r_sm w < slabCut (2 * M + 2)},
    (isOpen_lt hr_cont continuous_const).mem_nhds hM,
    (D.slabOf_fin (2 * M + 4)).subset ?_⟩
  intro p hp
  rcases hp with ⟨w, ⟨⟨X', Y'⟩, rfl⟩, hw_lt⟩
  change r_sm (chimneyPoint b D O p X' Y') < slabCut (2 * M + 2) at hw_lt
  change D.slabOf p ≤ 2 * M + 4
  by_cases hY : ‖Y'.1‖ ≤ 1
  · have hm := rawHandle2_sub_halfBall D p (chimneyPoint_mem_rawHandle2_of_le_one D O p X' Y' hY)
    rcases hm with ⟨u, hu, hu_eq⟩
    have hslab := D.BR_sub_slab p ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), hu_eq⟩
    by_contra hgt; push Not at hgt
    have hlo : slabCut (D.slabOf p - 1) < r_sm (chimneyPoint b D O p X' Y') :=
      wallFreeSlabOn_gt_slabCut hδ_pos (by rwa [Nat.sub_add_cancel (by omega)] :
        chimneyPoint b D O p X' Y' ∈ wallFreeSlabOn r_sm slabCut δ_wall ((D.slabOf p - 1) + 1))
    have hmono : slabCut (2 * M + 2) ≤ slabCut (D.slabOf p - 1) := hslab_mono.monotone (by omega)
    linarith
  · push Not at hY
    let N : ℕ := max M (D.slabOf p)
    have hs := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
      O p X' Y' hY.le (N := N) (by omega)
    let θ' : unitSphere 3 := ⟨(1 / ‖Y'.1‖) • Y'.1, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
    let w' : Metric.closedBall (0 : Euc 2) 2 :=
      ⟨X'.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X'.2])⟩
    let z := rawTubePt D p w' θ'
    let τ := (‖Y'.1‖ - 1) * (b - F z)
    let y := chimneyPoint b D O p X' Y'
    have hy_eq : y = O.Φ_N N τ z := hs.1
    have hFy_Icc := chimneyPoint_F_mem_Icc hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p X' Y'
    have hFz_Icc := F_rawTubePt_mem_Icc D p w' θ'
    have hav_back_N : ∀ s ∈ Set.uIcc 0 (-τ), O.Φ_N N s y ∉ obsSet D := fun s hs' => by
      rw [Set.uIcc_of_ge (by linarith [hs.2.2.1])] at hs'
      rw [hy_eq, O.ΦN_add]
      exact fun h => hs.2.2.2.2.2 (s + τ) ⟨by linarith [hs'.1], by linarith [hs'.2, hs.2.2.2.1]⟩
        (obsSet_subset_clObsSet D h)
    have hagree := O.agree_N N M y (-τ)
      (lt_of_lt_of_le hw_lt (hslab_mono.monotone (by omega))) hw_lt
      hFy_Icc.1 hFy_Icc.2 (by rw [hs.2.1]; linarith [hFz_Icc.1]) (by rw [hs.2.1]; linarith [hFz_Icc.2])
      hav_back_N
    have hav_back_M : ∀ s ∈ Set.uIcc 0 (-τ), O.Φ_N M s y ∉ obsSet D := fun s hs' => by
      rw [← hagree s hs']; exact hav_back_N s hs'
    have htr := O.trap_N M y (-τ) hw_lt hFy_Icc.1 hFy_Icc.2
      (by rw [hs.2.1]; linarith [hFz_Icc.1]) (by rw [hs.2.1]; linarith [hFz_Icc.2])
      hav_back_M (-τ) Set.right_mem_uIcc
    have hz_back : O.Φ_N M (-τ) y = z := by
      rw [← hagree (-τ) Set.right_mem_uIcc, hy_eq, O.ΦN_add, neg_add_cancel, O.ΦN_zero]
    rw [hz_back] at htr
    have hz_slab : z ∈ wallFreeSlabOn r_sm slabCut δ_wall (D.slabOf p) :=
      D.BR_sub_slab p ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
        (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w' θ')), rfl⟩
    by_contra hgt; push Not at hgt
    have hlo : slabCut (D.slabOf p - 1) < r_sm z :=
      wallFreeSlabOn_gt_slabCut hδ_pos (by rwa [Nat.sub_add_cancel (by omega)] :
        z ∈ wallFreeSlabOn r_sm slabCut δ_wall ((D.slabOf p - 1) + 1))
    have hmono : slabCut (2 * M + 3) ≤ slabCut (D.slabOf p - 1) := hslab_mono.monotone (by omega)
    linarith [htr.1]

set_option maxHeartbeats 400000 in
/-- **Outer-Annulus Exact Flowline Lemma (`outer_attach_flowline_exact`)**:
For ANY critical point `p`, `α ∈ unitSphere 2`, `θ ∈ unitSphere 3`, and `r ∈ [1/2, 1]`, let
`z_A := (D.φ p).symm (prodEucIso 2 3 (√(ε(r²+1)) • α, √ε • (r • θ)))` (= `rawAttachPt`).
Because `‖u‖² ‖v'‖² = ε² r² (r² + 1) ≥ (5/16) ε²` implies `‖u‖² + ‖v'‖² ≥ (√5/2) ε > ε/4` by AM–GM:
1. The ENTIRE forward trajectory from `z_A` to `rawTubePt D p (rhoBelt r • α) θ` stays in
   `openMorseAnnulus D p` (avoiding `clObsSet D`)!
2. At `c ∈ [r, 1]` with `a_c := (r / c) * √((r² + 1) / (c² + 1))`, the point
   `chimneyPoint b D O p (a_c • α) (c • θ)` lies **EXACTLY** on the `O.Φ_ext` trajectory from `z_A`!
3. At `c = 1`, it hits `rawTubePt D p (rhoBelt r • α) θ` **EXACTLY**!
4. Combined with `down_from_rawAttachPt_exact` and `up_from_tube_coords_exact`, the FULL flowline
   from `T.attach2Map p q` (`F = a`) through `z_A` and `rawTubePt` to `T.loTube p (rhoBelt r • α, θ)`
   (`F = b`) avoids `clObsSet D` at EVERY time `τ ∈ [0, b - a]`! -/
private lemma outer_attach_flowline_exact
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b)
    (α : unitSphere 2) (θ : unitSphere 3) {r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 1)
    {N : ℕ} (hNp : D.slabOf p ≤ 2 * N + 2) :
    let ε := D.ε p
    let zA := (D.φ p).symm (prodEucIso 2 3 (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1)))
    let wTop : Metric.closedBall (0 : Euc 2) 2 :=
      ⟨rhoBelt r • α.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (rhoBelt_nonneg (by linarith)),
          mem_sphere_zero_iff_norm.mp α.2, mul_one]
        linarith [rhoBelt_le_one (by linarith) hr2]⟩
    let zTop := rawTubePt D p wTop θ
    let tMid : ℝ := F zTop - (v - ε)
    0 ≤ tMid ∧
    F zA = v - ε ∧
    r_sm zA < slabCut (2 * N + 2) ∧
    (∀ τ ∈ Set.Icc 0 tMid, O.Φ_N N τ zA ∈ openMorseAnnulus D p) ∧
    O.Φ_N N tMid zA = zTop ∧
    (∀ (c : ℝ) (hc1 : r ≤ c) (hc2 : c ≤ 1),
      let ac : ℝ := (r / c) * Real.sqrt ((r ^ 2 + 1) / (c ^ 2 + 1))
      let zc := (D.φ p).symm (prodEucIso 2 3
        (Real.sqrt (ε * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt ε • (c • θ.1)))
      0 ≤ F zc - (v - ε) ∧ F zc - (v - ε) ≤ tMid ∧ O.Φ_N N (F zc - (v - ε)) zA = zc) ∧
    (∀ τ ∈ Set.Icc 0 (b - (v - ε)), O.Φ_N N τ zA ∉ clObsSet D) := by
  intro ε zA wTop zTop tMid
  have hε : 0 < ε := D.ε_pos p
  have hεR := D.ε_le_R p
  have hεgap := D.ε_le_gap p
  have hRp := D.R_pos p
  have hα : ‖α.1‖ = 1 := mem_sphere_zero_iff_norm.mp α.2
  have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have huA_sq : ‖Real.sqrt (ε * (r ^ 2 + 1)) • α.1‖ ^ 2 = ε * (r ^ 2 + 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity), hα]; ring
  have hvA_sq : ‖Real.sqrt ε • (r • θ.1)‖ ^ 2 = ε * r ^ 2 := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by linarith), mul_pow, mul_pow,
      Real.sq_sqrt hε.le, hθ]; ring
  have hyA_sq : ‖prodEucIso 2 3 (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1))‖ ^ 2 =
      ε * (2 * r ^ 2 + 1) := by
    rw [prodEucIso_norm_sq, huA_sq, hvA_sq]; ring
  have hyA_ball : prodEucIso 2 3 (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1)) ∈
      Metric.ball (0 : Euc5) (D.R p / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hr2_le : r ^ 2 ≤ 1 := by nlinarith
    have hle3 : ε * (2 * r ^ 2 + 1) ≤ 3 * ε := by nlinarith
    nlinarith [norm_nonneg (prodEucIso 2 3 (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1)))]
  have hyA_tgt : prodEucIso 2 3 (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1)) ∈ (D.φ p).target :=
    D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hyA_ball))
  have hyA_ncl : prodEucIso 2 3 (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1)) ∉
      Metric.closedBall (0 : Euc5) (Real.sqrt (ε / 4)) := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le]
    have hsq : Real.sqrt (ε / 4) ^ 2 < ‖prodEucIso 2 3 (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1))‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity), hyA_sq]; nlinarith
    nlinarith [Real.sqrt_nonneg (ε / 4),
      norm_nonneg (prodEucIso 2 3 (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1)))]
  have hzA_ann : zA ∈ openMorseAnnulus D p := ⟨_, ⟨hyA_ball, hyA_ncl⟩, rfl⟩
  have hFzA : F zA = v - ε := by
    dsimp only [zA]; rw [D.φ_quad p _ hyA_tgt, morseQuad_prodEucIso_23]
    unfold morseModel; rw [huA_sq, hvA_sq]; ring
  have hFzTop : F zTop = v + ε * (1 - r ^ 2 * (r ^ 2 + 1)) := by
    dsimp only [zTop]; rw [F_rawTubePt D p wTop θ]
    have hw_sq : ‖wTop.1‖ ^ 2 = rhoBelt r ^ 2 := by
      dsimp only [wTop]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rhoBelt_nonneg (by linarith)), hα, mul_one]
    rw [hw_sq]
    have h2rho := two_mul_rhoBelt_sq r
    nlinarith
  have htMid_nn : 0 ≤ tMid := by
    dsimp only [tMid]; rw [hFzTop]
    have hr2_le : r ^ 2 ≤ 1 := by nlinarith
    have hle2 : r ^ 2 * (r ^ 2 + 1) ≤ 2 := by nlinarith
    nlinarith
  have hFzA_ge : a ≤ F zA := by
    rw [hFzA]; have : ε ≤ (v - a) / 4000 := hεgap.trans (by linarith [min_le_left (v - a) (b - v)])
    linarith
  have hFzTop_le : F zTop ≤ b := (F_rawTubePt_mem_Icc D p wTop θ).2
  have hzA_slab : zA ∈ wallFreeSlabOn r_sm slabCut δ_wall (D.slabOf p) :=
    D.BR_sub_slab p ⟨_, Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hyA_ball), rfl⟩
  have hzrA : r_sm zA < slabCut (2 * N + 2) :=
    lt_of_lt_of_le (wallFreeSlabOn_lt_slabCut hδ_pos hzA_slab) (hslab_mono.monotone hNp)
  have hγ_cont : Continuous (fun τ => O.Φ_N N τ zA) :=
    (O.ΦN_sm N).continuous.comp (continuous_id.prodMk continuous_const)
  -- Step 1: Stay strictly inside `openMorseAnnulus D p` on `[0, tMid]`!
  have hstay : ∀ τ ∈ Set.Icc 0 tMid, O.Φ_N N τ zA ∈ openMorseAnnulus D p := by
    by_contra hnot; push Not at hnot
    let Bad : Set ℝ := {τ ∈ Set.Icc 0 tMid | O.Φ_N N τ zA ∉ openMorseAnnulus D p}
    have hBad_ne : Bad.Nonempty := by rcases hnot with ⟨τ, hτ, hno⟩; exact ⟨τ, hτ, hno⟩
    have hBad_cl : IsClosed Bad := isClosed_Icc.inter ((isOpen_openMorseAnnulus D p).isClosed_compl.preimage hγ_cont)
    let τ₁ : ℝ := sInf Bad
    have hτ₁_mem : τ₁ ∈ Bad := hBad_cl.csInf_mem hBad_ne ⟨0, fun _ h => h.1.1⟩
    have hτ₁_pos : 0 < τ₁ := lt_of_le_of_ne hτ₁_mem.1.1 fun h0 => by
      have h0' := hτ₁_mem.2; rw [← h0, O.ΦN_zero N] at h0'; exact h0' hzA_ann
    have hin_Ico : ∀ s ∈ Set.Ico 0 τ₁, O.Φ_N N s zA ∈ openMorseAnnulus D p := fun s hs => by
      by_contra hno
      have hge := csInf_le ⟨0, fun _ h => (by exact h.1.1)⟩ (show s ∈ Bad from ⟨⟨hs.1, hs.2.le.trans hτ₁_mem.1.2⟩, hno⟩)
      linarith [hs.2]
    have hlim := halfBall_closure_of_openAnnulus_limit D p hγ_cont hτ₁_pos hin_Ico
    have hin_Icc : ∀ s ∈ Set.Icc 0 τ₁,
        O.Φ_N N s zA ∈ (D.φ p).symm '' (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := fun s hs => by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · rcases hlim with ⟨y, ⟨hy_cb, hy_nb⟩, hy_eq⟩
        refine ⟨y, ⟨hy_cb, fun h0 => hy_nb ?_⟩, hy_eq⟩
        rw [h0, Metric.mem_ball, dist_self]; exact Real.sqrt_pos.mpr (by positivity)
      · rcases hin_Ico s ⟨hs.1, hlt⟩ with ⟨y, ⟨hy_b, hy_cl⟩, hy_eq⟩
        refine ⟨y, ⟨Metric.ball_subset_closedBall hy_b, fun h0 => hy_cl ?_⟩, hy_eq⟩
        rw [h0, Metric.mem_closedBall, dist_self]; exact Real.sqrt_nonneg _
    have hav_obs : ∀ s ∈ Set.uIcc 0 τ₁, O.Φ_N N s zA ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_le hτ₁_pos.le] at hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · rcases hlim with ⟨y, ⟨hy_cb, hy_nb⟩, hy_eq⟩
        rw [← hy_eq, mem_obsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) hy_cb)]
        exact hy_nb
      · rcases hin_Ico s ⟨hs.1, hlt⟩ with ⟨y, ⟨hy_b, hy_cl⟩, hy_eq⟩
        rw [← hy_eq, mem_obsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy_b))]
        exact fun hb => hy_cl (Metric.ball_subset_closedBall hb)
    have htr := O.trap_N N zA τ₁ hzrA hFzA_ge (by linarith) (by linarith) (by linarith [hτ₁_mem.1.2]) hav_obs
    have hW_seg : ∀ s ∈ Set.Icc 0 τ₁, O.Φ_N N s zA ∈ O.W_N N := fun s hs =>
      (htr s (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact hs)).2.2
    have hex := O.morse23_exact_on_segment hF_sm hτ₁_pos.le hW_seg hin_Icc
    have h0_val : (prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 zA)) =
        (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1)) := by
      rw [O.ΦN_zero]; dsimp only [zA]
      rw [(D.φ p).right_inv hyA_tgt, (prodEucIso 2 3).symm_apply_apply]
    rcases hlim with ⟨y₁, ⟨hy₁_cb, _⟩, hy₁_eq⟩
    have hy₁_tgt : y₁ ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hy₁_cb)
    set pt₁ := (prodEucIso 2 3).symm y₁
    have hy₁_val : (prodEucIso 2 3).symm (D.φ p (O.Φ_N N τ₁ zA)) = pt₁ := by
      rw [← hy₁_eq, (D.φ p).right_inv hy₁_tgt]
    have hprod := hex.1 τ₁ ⟨hτ₁_pos.le, le_rfl⟩
    dsimp only at hprod
    rw [h0_val, hy₁_val, huA_sq, hvA_sq] at hprod
    have hmono := hex.2.1 0 ⟨le_rfl, hτ₁_pos.le⟩ τ₁ ⟨hτ₁_pos.le, le_rfl⟩ hτ₁_pos.le
    dsimp only at hmono
    rw [h0_val, hy₁_val, huA_sq, hvA_sq] at hmono
    -- Upper bound `‖pt₁.2‖² ≤ ε`:
    have hF_y₁ : F (O.Φ_N N τ₁ zA) = v - ‖pt₁.1‖ ^ 2 + ‖pt₁.2‖ ^ 2 := by
      rw [← hy₁_eq, D.φ_quad p _ hy₁_tgt]
      have : y₁ = prodEucIso 2 3 pt₁ := ((prodEucIso 2 3).apply_symm_apply y₁).symm
      rw [this, morseQuad_prodEucIso_23]; unfold morseModel; ring
    have hF_le : F (O.Φ_N N τ₁ zA) ≤ F zTop := by
      have h1 := (htr τ₁ (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτ₁_pos.le, le_rfl⟩)).2.1
      have ht : τ₁ ≤ F zTop - (v - ε) := hτ₁_mem.1.2
      linarith
    have hdiff_le : ‖pt₁.2‖ ^ 2 - ‖pt₁.1‖ ^ 2 ≤ ε - ε * r ^ 2 * (r ^ 2 + 1) := by linarith
    have hv₁_le : ‖pt₁.2‖ ^ 2 ≤ ε := by
      by_contra hgt; push Not at hgt
      have hfac : 0 < (‖pt₁.2‖ ^ 2 - ε) * (‖pt₁.2‖ ^ 2 + ε * r ^ 2 * (r ^ 2 + 1)) :=
        mul_pos (by linarith) (by positivity)
      nlinarith only [hfac, hprod, hdiff_le, hgt, sq_nonneg ‖pt₁.1‖, sq_nonneg ‖pt₁.2‖]
    have hy₁_nsq : ‖y₁‖ ^ 2 = ‖pt₁.1‖ ^ 2 + ‖pt₁.2‖ ^ 2 := by
      have : y₁ = prodEucIso 2 3 pt₁ := ((prodEucIso 2 3).apply_symm_apply y₁).symm
      rw [this, prodEucIso_norm_sq]
    -- Strictly inside `ball 0 (R p / 2)`:
    have hy₁_ball : y₁ ∈ Metric.ball (0 : Euc5) (D.R p / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hr2_le : r ^ 2 ≤ 1 := by nlinarith only [hr1, hr2]
      have hle3 : ‖y₁‖ ^ 2 ≤ 3 * ε := by nlinarith only [hy₁_nsq, hmono.1, hv₁_le, hr2_le, hε]
      nlinarith only [hle3, hεR, hRp, hε, norm_nonneg y₁]
    -- Strictly outside `closedBall 0 √(ε / 4)` by AM–GM!
    have hy₁_ncl : y₁ ∉ Metric.closedBall (0 : Euc5) (Real.sqrt (ε / 4)) := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le]
      have hamgm : 4 * (ε * (r ^ 2 + 1) * (ε * r ^ 2)) ≤ (‖pt₁.1‖ ^ 2 + ‖pt₁.2‖ ^ 2) ^ 2 := by
        nlinarith only [hprod, sq_nonneg (‖pt₁.1‖ ^ 2 - ‖pt₁.2‖ ^ 2)]
      have h54 : (5 / 4 : ℝ) * ε ^ 2 ≤ 4 * (ε * (r ^ 2 + 1) * (ε * r ^ 2)) := by
        have hr2_ge : (1 / 4 : ℝ) ≤ r ^ 2 := by nlinarith only [hr1]
        have hr4 : (5 / 16 : ℝ) ≤ r ^ 2 * (r ^ 2 + 1) := by nlinarith only [hr2_ge]
        nlinarith only [hr4, sq_nonneg ε]
      have hgt_sq : (ε / 4) < ‖y₁‖ ^ 2 := by
        rw [hy₁_nsq]; nlinarith only [hamgm, h54, hε, sq_nonneg ‖pt₁.1‖, sq_nonneg ‖pt₁.2‖]
      have hsq : Real.sqrt (ε / 4) ^ 2 < ‖y₁‖ ^ 2 := by rwa [Real.sq_sqrt (by positivity)]
      nlinarith only [hsq, Real.sqrt_nonneg (ε / 4), norm_nonneg y₁]
    exact hτ₁_mem.2 ⟨y₁, ⟨hy₁_ball, hy₁_ncl⟩, hy₁_eq⟩
  -- Step 2: Apply `morse23_exact_on_segment` on `[0, tMid]`!
  have hav_mid : ∀ s ∈ Set.uIcc 0 tMid, O.Φ_N N s zA ∉ obsSet D := fun s hs => by
    rw [Set.uIcc_of_le htMid_nn] at hs
    rcases hstay s hs with ⟨y, ⟨hy_b, hy_cl⟩, hy_eq⟩
    rw [← hy_eq, mem_obsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy_b))]
    exact fun hb => hy_cl (Metric.ball_subset_closedBall hb)
  have htr_mid := O.trap_N N zA tMid hzrA hFzA_ge (by linarith) (by linarith) (by linarith) hav_mid
  have hW_mid : ∀ s ∈ Set.Icc 0 tMid, O.Φ_N N s zA ∈ O.W_N N := fun s hs =>
    (htr_mid s (by rw [Set.uIcc_of_le htMid_nn]; exact hs)).2.2
  have hin_mid : ∀ s ∈ Set.Icc 0 tMid,
      O.Φ_N N s zA ∈ (D.φ p).symm '' (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := fun s hs => by
    rcases hstay s hs with ⟨y, ⟨hy_b, hy_cl⟩, hy_eq⟩
    refine ⟨y, ⟨Metric.ball_subset_closedBall hy_b, fun h0 => hy_cl ?_⟩, hy_eq⟩
    rw [h0, Metric.mem_closedBall, dist_self]; exact Real.sqrt_nonneg _
  have hex_mid := O.morse23_exact_on_segment hF_sm htMid_nn hW_mid hin_mid
  have h0_val : (prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 zA)) =
      (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1)) := by
    rw [O.ΦN_zero]; dsimp only [zA]
    rw [(D.φ p).right_inv hyA_tgt, (prodEucIso 2 3).symm_apply_apply]
  have hvA_ne : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 zA))).2 ≠ 0 := by
    rw [h0_val]; intro h0; dsimp only at h0
    have hsq : ‖Real.sqrt ε • (r • θ.1)‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [hvA_sq] at hsq
    have hr2_pos : 0 < r ^ 2 := by nlinarith
    nlinarith only [hsq, hε, hr2_pos]
  -- Helper: evaluate `O.Φ_N N τ zA` for any `c ∈ [r, 1]`!
  have heval_c : ∀ (c : ℝ) (hc1 : r ≤ c) (hc2 : c ≤ 1),
      let ac : ℝ := (r / c) * Real.sqrt ((r ^ 2 + 1) / (c ^ 2 + 1))
      let zc := (D.φ p).symm (prodEucIso 2 3
        (Real.sqrt (ε * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt ε • (c • θ.1)))
      0 ≤ F zc - (v - ε) ∧ F zc - (v - ε) ≤ tMid ∧ O.Φ_N N (F zc - (v - ε)) zA = zc := by
    intro c hc1 hc2 ac zc
    have hc_pos : 0 < c := by linarith
    have hac_nn : 0 ≤ ac := mul_nonneg (div_nonneg (by linarith) hc_pos.le) (Real.sqrt_nonneg _)
    have huc_sq : ‖Real.sqrt (ε * (c ^ 2 + 1)) • (ac • α.1)‖ ^ 2 = ε * r ^ 2 * (r ^ 2 + 1) / c ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hac_nn, hα, mul_one, mul_pow,
        Real.sq_sqrt (by positivity)]
      dsimp only [ac]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hc2p : c ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hc_pos.ne', hc2p]
    have hvc_sq : ‖Real.sqrt ε • (c • θ.1)‖ ^ 2 = ε * c ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hc_pos.le, hθ, mul_one, mul_pow,
        Real.sq_sqrt hε.le]
    have hyc_sq : ‖prodEucIso 2 3 (Real.sqrt (ε * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt ε • (c • θ.1))‖ ^ 2 ≤ 3 * ε := by
      rw [prodEucIso_norm_sq, huc_sq, hvc_sq]
      have h1 : ε * r ^ 2 * (r ^ 2 + 1) / c ^ 2 ≤ ε * (r ^ 2 + 1) := by
        rw [div_le_iff₀ (by positivity)]
        have : r ^ 2 ≤ c ^ 2 := by nlinarith only [hr1, hc1]
        have hpos : 0 ≤ ε * (r ^ 2 + 1) := by positivity
        nlinarith only [this, hpos]
      have hr2_le : r ^ 2 ≤ 1 := by nlinarith only [hr1, hr2]
      have hc2_le : c ^ 2 ≤ 1 := by nlinarith only [hc_pos, hc2]
      nlinarith only [h1, hε, hr2_le, hc2_le]
    have hyc_tgt : prodEucIso 2 3 (Real.sqrt (ε * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt ε • (c • θ.1)) ∈ (D.φ p).target :=
      D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        nlinarith only [hyc_sq, hεR, hRp, hε,
          norm_nonneg (prodEucIso 2 3 (Real.sqrt (ε * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt ε • (c • θ.1)))]))
    have hFzc : F zc = v - ε * r ^ 2 * (r ^ 2 + 1) / c ^ 2 + ε * c ^ 2 := by
      dsimp only [zc]; rw [D.φ_quad p _ hyc_tgt, morseQuad_prodEucIso_23]
      unfold morseModel; rw [huc_sq, hvc_sq]; ring
    have hτc_nn : 0 ≤ F zc - (v - ε) := by
      rw [hFzc]
      have h1 : ε * r ^ 2 * (r ^ 2 + 1) / c ^ 2 ≤ ε * (r ^ 2 + 1) := by
        rw [div_le_iff₀ (by positivity)]
        have : r ^ 2 ≤ c ^ 2 := by nlinarith only [hr1, hc1]
        have hpos : 0 ≤ ε * (r ^ 2 + 1) := by positivity
        nlinarith only [this, hpos]
      have h2 : r ^ 2 ≤ c ^ 2 := by nlinarith only [hr1, hc1]
      nlinarith only [h1, h2, hε]
    have hτc_le : F zc - (v - ε) ≤ tMid := by
      dsimp only [tMid]; rw [hFzc, hFzTop]
      have h2 : c ^ 2 ≤ 1 := by nlinarith only [hc_pos, hc2]
      have h1 : ε * r ^ 2 * (r ^ 2 + 1) ≤ ε * r ^ 2 * (r ^ 2 + 1) / c ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hr_nn : 0 ≤ ε * r ^ 2 * (r ^ 2 + 1) := by positivity
        nlinarith only [h2, hr_nn]
      nlinarith only [h1, h2, hε]
    refine ⟨hτc_nn, hτc_le, ?_⟩
    set τc := F zc - (v - ε)
    have hτc_mem : τc ∈ Set.Icc 0 tMid := ⟨hτc_nn, hτc_le⟩
    have hprod := hex_mid.1 τc hτc_mem
    have hvec := hex_mid.2.2 hvA_ne τc hτc_mem
    dsimp only at hprod hvec
    rcases hin_mid τc hτc_mem with ⟨y, ⟨hy_cb, _⟩, hy_eq⟩
    have hy_tgt : y ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hy_cb)
    set pt := (prodEucIso 2 3).symm y
    have hy_val : (prodEucIso 2 3).symm (D.φ p (O.Φ_N N τc zA)) = pt := by
      rw [← hy_eq, (D.φ p).right_inv hy_tgt]
    rw [h0_val, hy_val, huA_sq, hvA_sq] at hprod
    rw [h0_val, hy_val, hvA_sq] at hvec
    have hF_τc : F (O.Φ_N N τc zA) = F zc := by
      have h1 := (htr_mid τc (by rw [Set.uIcc_of_le htMid_nn]; exact hτc_mem)).2.1
      rw [hFzA] at h1; dsimp only [τc] at h1; linarith
    have hF_pt : F (O.Φ_N N τc zA) = v - ‖pt.1‖ ^ 2 + ‖pt.2‖ ^ 2 := by
      rw [← hy_eq, D.φ_quad p _ hy_tgt]
      have : y = prodEucIso 2 3 pt := ((prodEucIso 2 3).apply_symm_apply y).symm
      rw [this, morseQuad_prodEucIso_23]; unfold morseModel; ring
    -- Quadratic factoring `(‖pt.2‖² - ε c²)(‖pt.2‖² + ε r²(r²+1)/c²) = 0`!
    set A := ε * c ^ 2
    set B := ε * r ^ 2 * (r ^ 2 + 1) / c ^ 2
    have hAB_prod : A * B = ε * (r ^ 2 + 1) * (ε * r ^ 2) := by
      dsimp only [A, B]; field_simp [hc_pos.ne']
    have hAB_diff : ‖pt.2‖ ^ 2 - ‖pt.1‖ ^ 2 = A - B := by
      dsimp only [A, B]; linarith
    have hfac0 : (‖pt.2‖ ^ 2 - A) * (‖pt.2‖ ^ 2 + B) = 0 := by
      have h1 : ‖pt.2‖ ^ 2 * (‖pt.2‖ ^ 2 - (A - B)) = A * B := by
        rw [← hAB_diff, hAB_prod]; linear_combination hprod
      linear_combination h1
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hv_eq : ‖pt.2‖ ^ 2 = ε * c ^ 2 := by
      rcases mul_eq_zero.mp hfac0 with h | h
      · linarith
      · linarith [hvec.1]
    have hrat : ‖pt.2‖ ^ 2 / (ε * r ^ 2) = (c / r) ^ 2 := by
      rw [hv_eq]; field_simp [hε.ne', (show r ≠ 0 by linarith)]
    have hsq_rat : Real.sqrt (‖pt.2‖ ^ 2 / (ε * r ^ 2)) = c / r := by
      rw [hrat, Real.sqrt_sq (div_nonneg hc_pos.le (by linarith))]
    have hpt2 : pt.2 = Real.sqrt ε • (c • θ.1) := by
      rw [hvec.2.2, hsq_rat, smul_smul, smul_smul, smul_smul]
      congr 1; field_simp [(show r ≠ 0 by linarith)]
    have hpt1 : pt.1 = Real.sqrt (ε * (c ^ 2 + 1)) • (ac • α.1) := by
      rw [hvec.2.1, hsq_rat, smul_smul, smul_smul]
      congr 1
      dsimp only [ac]
      have hLHS : 1 / (c / r) * Real.sqrt (ε * (r ^ 2 + 1)) = (r / c) * Real.sqrt (ε * (r ^ 2 + 1)) := by
        field_simp [hc_pos.ne', (show r ≠ 0 by linarith)]
      rw [hLHS]
      have hsq_eq : Real.sqrt (ε * (c ^ 2 + 1)) * Real.sqrt ((r ^ 2 + 1) / (c ^ 2 + 1)) =
          Real.sqrt (ε * (r ^ 2 + 1)) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [(show c ^ 2 + 1 ≠ 0 by positivity)]
      rw [← hsq_eq]; ring
    rw [← hy_eq]
    have hy_pt : y = prodEucIso 2 3 pt := ((prodEucIso 2 3).apply_symm_apply y).symm
    rw [hy_pt]; dsimp only [zc]; congr 1; congr 1; exact Prod.ext hpt1 hpt2
  -- Step 3: Evaluate at `c = 1` to get `O.Φ_N N tMid zA = zTop`!
  have htop : O.Φ_N N tMid zA = zTop := by
    have h1 := heval_c 1 hr2 le_rfl
    dsimp only at h1
    have hz1_eq : (D.φ p).symm (prodEucIso 2 3
        (Real.sqrt (ε * (1 ^ 2 + 1)) • (((r / 1) * Real.sqrt ((r ^ 2 + 1) / (1 ^ 2 + 1))) • α.1),
         Real.sqrt ε • ((1 : ℝ) • θ.1))) = zTop := by
      dsimp only [zTop, rawTubePt, wTop, rhoBelt]
      congr 1; congr 1; apply Prod.ext
      · have h11 : (1 : ℝ) ^ 2 + 1 = 2 := by norm_num
        rw [h11, div_one, mul_comm ε 2]
      · rw [one_smul]
    rw [hz1_eq] at h1
    exact h1.2.2
  -- Step 4: Combine `[0, tMid]` and `[tMid, b - (v - ε)]` via `up_from_tube_coords_exact`!
  have hav_all : ∀ τ ∈ Set.Icc 0 (b - (v - ε)), O.Φ_N N τ zA ∉ clObsSet D := by
    intro τ hτ
    by_cases hle : τ ≤ tMid
    · rcases hstay τ ⟨hτ.1, hle⟩ with ⟨y, ⟨hy_b, hy_cl⟩, hy_eq⟩
      rw [← hy_eq, mem_clObsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy_b))]
      exact hy_cl
    · push Not at hle
      have hzrTop : r_sm zTop < slabCut (2 * N + 2) :=
        lt_of_lt_of_le (wallFreeSlabOn_lt_slabCut hδ_pos
          (D.BR_sub_slab p ⟨_, Metric.closedBall_subset_closedBall (by linarith)
            (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p wTop θ)), rfl⟩))
          (hslab_mono.monotone hNp)
      have hup := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p
        (rawTubePt_u_sq_le_16 D p wTop θ) (rawTubePt_coord_norm_sq D p wTop θ).2.1 hzrTop
      have hsplit : O.Φ_N N τ zA = O.Φ_N N (τ - tMid) zTop := by
        rw [← htop, O.ΦN_add, sub_add_cancel]
      rw [hsplit]
      exact hup.2.2.2.2.1 (τ - tMid) ⟨by linarith, by change τ - tMid ≤ b - F zTop; dsimp only [tMid]; linarith [hτ.2]⟩
  exact ⟨htMid_nn, hFzA, hzrA, hstay, htop, heval_c, hav_all⟩

/-- Radial-stretch + flared-seam map `ModelH2 → unitDisk 2 × closedBall 0 2`. -/
private def toChim (q : ModelH2) : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 :=
  let d := modelH2ToDiskCap one_pos q
  let Y' := radialStretch3 d.2.1
  have hY' : ‖Y'‖ ≤ 2 := by
    rw [norm_radialStretch3]; exact cSeam_le_two (mem_closedBall_zero_iff.mp d.2.2)
  let X' := aMax ‖Y'‖ • d.1.1
  have hX' : ‖X'‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (aMax_pos (norm_nonneg Y'))]
    have h1 : aMax ‖Y'‖ ≤ 1 := aMax_le_one (norm_nonneg Y') hY'
    have h2 : ‖d.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.1.2
    nlinarith only [h1, h2, aMax_pos (norm_nonneg Y'), norm_nonneg d.1.1]
  (⟨X', mem_closedBall_zero_iff.mpr hX'⟩, ⟨Y', mem_closedBall_zero_iff.mpr hY'⟩)

private lemma continuous_toChim : Continuous toChim := by
  have hd : Continuous (modelH2ToDiskCap one_pos) := (modelH2ToDiskCap one_pos).continuous
  have hY' : Continuous (fun q : ModelH2 => radialStretch3 (modelH2ToDiskCap one_pos q).2.1) :=
    continuous_radialStretch3.comp (continuous_subtype_val.comp (continuous_snd.comp hd))
  have hX' : Continuous (fun q : ModelH2 =>
      aMax ‖radialStretch3 (modelH2ToDiskCap one_pos q).2.1‖ • (modelH2ToDiskCap one_pos q).1.1) :=
    (continuous_aMax.comp (continuous_norm.comp hY')).smul
      (continuous_subtype_val.comp (continuous_fst.comp hd))
  exact (hX'.subtype_mk _).prodMk (hY'.subtype_mk _)

private lemma injective_toChim : Function.Injective toChim := by
  intro q₁ q₂ hEq
  have hY_eq : radialStretch3 (modelH2ToDiskCap one_pos q₁).2.1 =
      radialStretch3 (modelH2ToDiskCap one_pos q₂).2.1 := congrArg (fun p => p.2.1) hEq
  have hd2_eq : (modelH2ToDiskCap one_pos q₁).2 = (modelH2ToDiskCap one_pos q₂).2 := by
    apply Subtype.ext
    have := congrArg radialUnstretch3 hY_eq
    rwa [radialUnstretch3_radialStretch3, radialUnstretch3_radialStretch3] at this
  have hX_eq : aMax ‖radialStretch3 (modelH2ToDiskCap one_pos q₁).2.1‖ • (modelH2ToDiskCap one_pos q₁).1.1 =
      aMax ‖radialStretch3 (modelH2ToDiskCap one_pos q₂).2.1‖ • (modelH2ToDiskCap one_pos q₂).1.1 :=
    congrArg (fun p => p.1.1) hEq
  rw [hY_eq] at hX_eq
  have hd1_eq : (modelH2ToDiskCap one_pos q₁).1 = (modelH2ToDiskCap one_pos q₂).1 :=
    Subtype.ext (smul_right_injective (Euc 2) (aMax_pos (norm_nonneg _)).ne' hX_eq)
  exact (modelH2ToDiskCap one_pos).injective (Prod.ext hd1_eq hd2_eq)

private lemma mem_range_toChim (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2) :
    (X', Y') ∈ Set.range toChim ↔ ‖X'.1‖ ≤ aMax ‖Y'.1‖ := by
  constructor
  · rintro ⟨q, hq⟩
    have hX_eq : aMax ‖radialStretch3 (modelH2ToDiskCap one_pos q).2.1‖ • (modelH2ToDiskCap one_pos q).1.1 = X'.1 :=
      congrArg (fun p => p.1.1) hq
    have hY_eq : radialStretch3 (modelH2ToDiskCap one_pos q).2.1 = Y'.1 :=
      congrArg (fun p => p.2.1) hq
    rw [← hX_eq, hY_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (aMax_pos (norm_nonneg Y'.1))]
    have h1 : ‖(modelH2ToDiskCap one_pos q).1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos q).1.2
    nlinarith only [h1, aMax_pos (norm_nonneg Y'.1)]
  · intro hle
    let Y : unitDisk 3 := ⟨radialUnstretch3 Y'.1, by
      change radialUnstretch3 Y'.1 ∈ Metric.closedBall (0 : Euc 3) 1
      rw [mem_closedBall_zero_iff, norm_radialUnstretch3]
      exact rOfC_le_one (mem_closedBall_zero_iff.mp Y'.2)⟩
    let X0 : unitDisk 2 := ⟨(aMax ‖Y'.1‖)⁻¹ • X'.1, by
      change (aMax ‖Y'.1‖)⁻¹ • X'.1 ∈ Metric.closedBall (0 : Euc 2) 1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (aMax_pos (norm_nonneg Y'.1)))]
      rw [inv_mul_le_iff₀ (aMax_pos (norm_nonneg Y'.1)), mul_one]; exact hle⟩
    refine ⟨(modelH2ToDiskCap one_pos).symm (X0, Y), ?_⟩
    ext1
    · apply Subtype.ext
      change aMax ‖radialStretch3 ((modelH2ToDiskCap one_pos ((modelH2ToDiskCap one_pos).symm (X0, Y))).2.1)‖ •
        ((modelH2ToDiskCap one_pos ((modelH2ToDiskCap one_pos).symm (X0, Y))).1.1) = X'.1
      rw [(modelH2ToDiskCap one_pos).apply_symm_apply]
      dsimp only [Y, X0]
      rw [radialStretch3_radialUnstretch3, smul_smul, mul_inv_cancel₀ (aMax_pos (norm_nonneg Y'.1)).ne', one_smul]
    · apply Subtype.ext
      change radialStretch3 ((modelH2ToDiskCap one_pos ((modelH2ToDiskCap one_pos).symm (X0, Y))).2.1) = Y'.1
      rw [(modelH2ToDiskCap one_pos).apply_symm_apply]
      exact radialStretch3_radialUnstretch3 Y'.1

private lemma obsSet_subset_iUnion_rawHandle2
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) :
    obsSet D ⊆ ⋃ q : CritInStrip5D F a b, rawHandle2 D q := by
  rintro x' hobs
  rcases Set.mem_iUnion.mp hobs with ⟨q, y, hyb, rfl⟩
  refine Set.mem_iUnion.mpr ⟨q, y, ⟨(prodEucIso 2 3).symm y, ?_, (prodEucIso 2 3).apply_symm_apply y⟩, rfl⟩
  have hny : ‖y‖ ^ 2 < D.ε q / 4 := by
    have h1 : ‖y‖ < Real.sqrt (D.ε q / 4) := by simpa [Metric.mem_ball, dist_zero_right] using hyb
    have h2 : ‖y‖ ^ 2 < Real.sqrt (D.ε q / 4) ^ 2 := by nlinarith only [h1, norm_nonneg y, Real.sqrt_nonneg (D.ε q / 4)]
    rwa [Real.sq_sqrt (div_nonneg (D.ε_pos q).le (by norm_num))] at h2
  have hsp : ‖((prodEucIso 2 3).symm y).1‖ ^ 2 + ‖((prodEucIso 2 3).symm y).2‖ ^ 2 = ‖y‖ ^ 2 := by
    have := prodEucIso_norm_sq ((prodEucIso 2 3).symm y); rw [(prodEucIso 2 3).apply_symm_apply] at this; exact this.symm
  exact ⟨by unfold morseModel; linarith [sq_nonneg ‖((prodEucIso 2 3).symm y).1‖, sq_nonneg ‖((prodEucIso 2 3).symm y).2‖, D.ε_pos q],
    by linarith [sq_nonneg ‖((prodEucIso 2 3).symm y).1‖, D.ε_pos q]⟩

/-- Ambient-valued handle map `ModelH2 → X`. -/
private def h2MapX
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v : ℝ} (b : ℝ)
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b) (q : ModelH2) : X :=
  chimneyPoint b D O p (toChim q).1 (toChim q).2

private lemma h2MapX_F_eq_b_iff
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b) (q : ModelH2) :
    F (h2MapX b D O p q) = b ↔ q.1 ∈ ModelBelt2 := by
  constructor
  · intro hFb
    have hd2_le : ‖(modelH2ToDiskCap one_pos q).2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos q).2.2
    have hY'_le : ‖(toChim q).2.1‖ ≤ 2 := mem_closedBall_zero_iff.mp (toChim q).2.2
    have hY'_eq2 : ‖(toChim q).2.1‖ = 2 := by
      by_contra hne
      have hlt2 : ‖(toChim q).2.1‖ < 2 := lt_of_le_of_ne hY'_le hne
      by_cases hle1 : ‖(toChim q).2.1‖ ≤ 1
      · have hF_le := (rawHandle2_F_bounds D p (chimneyPoint_mem_rawHandle2_of_le_one D O p (toChim q).1 (toChim q).2 hle1)).2
        have hε2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
        unfold h2MapX at hFb
        linarith [D.ε_pos p]
      · push Not at hle1
        have hs := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
          O p (toChim q).1 (toChim q).2 hle1.le (N := D.slabOf p) (by omega)
        let θ' : unitSphere 3 := ⟨(1 / ‖(toChim q).2.1‖) • (toChim q).2.1, by
          rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
        let w' : Metric.closedBall (0 : Euc 2) 2 :=
          ⟨(toChim q).1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (toChim q).1.2])⟩
        have hFz_lt : F (rawTubePt D p w' θ') < b := by
          have hFz := F_rawTubePt D p w' θ'
          have hε2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
          rw [hFz]; nlinarith only [hε2, sq_nonneg ‖w'.1‖, D.ε_pos p, hvb]
        unfold h2MapX at hFb
        rw [hs.2.1] at hFb
        nlinarith only [hFb, hlt2, hFz_lt]
    have hc2 : cSeam ‖(modelH2ToDiskCap one_pos q).2.1‖ = 2 := by
      rw [← norm_radialStretch3]; exact hY'_eq2
    have hd2_1 : ‖(modelH2ToDiskCap one_pos q).2.1‖ = 1 := by
      unfold cSeam at hc2; split_ifs at hc2 <;> linarith
    exact (modelH2ToDiskCap_mem_ModelBelt2 one_pos q).mp (mem_sphere_zero_iff_norm.mpr hd2_1)
  · intro hB
    have hd2 : ‖(modelH2ToDiskCap one_pos q).2.1‖ = 1 :=
      mem_sphere_zero_iff_norm.mp ((modelH2ToDiskCap_mem_ModelBelt2 one_pos q).mpr hB)
    have hY'_norm : ‖(toChim q).2.1‖ = 2 := by
      change ‖radialStretch3 (modelH2ToDiskCap one_pos q).2.1‖ = 2
      rw [norm_radialStretch3, hd2, cSeam_one]
    have hs := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
      O p (toChim q).1 (toChim q).2 (by rw [hY'_norm]; norm_num) (N := D.slabOf p) (by omega)
    unfold h2MapX
    have hF1 := hs.2.1
    rw [hF1]
    set w' : Metric.closedBall (0 : Euc 2) 2 :=
      ⟨(toChim q).1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (toChim q).1.2])⟩
    set θ' : unitSphere 3 := ⟨(1 / ‖(toChim q).2.1‖) • (toChim q).2.1, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos (by rw [hY'_norm]; norm_num)), one_div, inv_mul_cancel₀ (by rw [hY'_norm]; norm_num)]⟩
    set z := rawTubePt D p w' θ'
    change F z + (‖(toChim q).2.1‖ - 1) * (b - F z) = b
    rw [hY'_norm]; ring

private lemma h2MapX_belt_val
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    {hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    {O : ObstacleAvoidingFlow5D D}
    (T : Morse2TrajectoriesData5D hF_sm hreg_b D O)
    (p : CritInStrip5D F a b) (q : ModelBelt2) :
    h2MapX b D O p ⟨q.1, q.2.1⟩ = (T.belt2Map p q).1 := by
  have hd2 : ‖(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ((modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr q.2)
  have hY' : radialStretch3 (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1 =
      (2 : ℝ) • (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1 := radialStretch3_eq_two_smul hd2
  have hY'_norm : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ = 2 := by
    change ‖radialStretch3 (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1‖ = 2
    rw [norm_radialStretch3, hd2, cSeam_one]
  unfold h2MapX
  rw [T.belt2Map_eq_loTube p q, T.loTube_val p]
  unfold chimneyPoint
  rw [dite_eq_right (by linarith [hY'_norm])]
  let θ' : unitSphere 3 := ⟨(1 / ‖(toChim ⟨q.1, q.2.1⟩).2.1‖) • (toChim ⟨q.1, q.2.1⟩).2.1, by
    rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos (by rw [hY'_norm]; norm_num)), one_div, inv_mul_cancel₀ (by rw [hY'_norm]; norm_num)]⟩
  let w' : Metric.closedBall (0 : Euc 2) 2 :=
    ⟨(toChim ⟨q.1, q.2.1⟩).1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (toChim ⟨q.1, q.2.1⟩).1.2])⟩
  have hθ_eq : θ' =
      ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1,
       (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr q.2⟩ := by
    apply Subtype.ext
    change (1 / ‖(toChim ⟨q.1, q.2.1⟩).2.1‖) • radialStretch3 (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1 = _
    rw [hY'_norm, hY', smul_smul]; norm_num
  have hw_eq : w' =
      ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1,
       mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.2])⟩ := by
    apply Subtype.ext
    change aMax ‖radialStretch3 (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1‖ • (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1 = _
    have h2 : ‖radialStretch3 (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1‖ = 2 := hY'_norm
    rw [h2, aMax_two, one_smul]
  change O.Φ_ext ((‖(toChim ⟨q.1, q.2.1⟩).2.1‖ - 1) * (b - F (rawTubePt D p w' θ'))) (rawTubePt D p w' θ') = _
  rw [hY'_norm, hθ_eq, hw_eq]
  norm_num

/-- **Complete Pure 2-Handle Strip Package (`Morse2LayerPackage5D`)**:
Constructs `Lower2HandleCobordism5D` on `{x : X // a ≤ F x ∧ F x ≤ b}` with `lo.attach2`,
`lo.belt2`, and `T.loFlow` matching `T` **identically**, together with ALL six lower axioms of
`Regular23HandleCobordism5D` and uniform odd/even wall trapping on `collarLo` and `H2 p`! -/
structure Morse2LayerPackage5D
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x)
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D)
    (T : Morse2TrajectoriesData5D hF_sm hreg_b D O) where
  lo : Lower2HandleCobordism5D {x : X // a ≤ F x ∧ F x ≤ b}
    {x : X // F x = a} {x : X // F x = b} (CritInStrip5D F a b)
  topEmb_val : ∀ y : {x : X // F x = b}, (lo.topEmb y).1 = y.1
  attach2_val : ∀ (p : CritInStrip5D F a b) (q : ModelA2),
    (lo.attach2 p q).1 = T.attach2Map p q
  belt2_eq : lo.belt2 = T.belt2Map
  collarLo_bot_val : ∀ x : {x : X // F x = a},
    (lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1 = x.1
  loFlow_collar : ∀ (m : ((⋃ p, T.attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set {x : X // F x = a})),
    lo.topEmb (T.loFlow m).1 = (lo.collarLoHomeo.symm (m.1, ⟨1 / 3, by norm_num, le_rfl⟩)).1
  lo_inter_collar_H2 : ∀ (p : CritInStrip5D F a b) (m : {x : X // F x = a})
    (t : Set.Icc (0 : ℝ) (1 / 3)) (q : ModelH2),
    (lo.collarLoHomeo.symm (m, t)).1 = ((lo.h2Chart p).symm q).1 →
      ∃ hA : q.1 ∈ ModelA2, t.1 = 1 / 3 ∧ m = (lo.attach2 p ⟨q.1, hA⟩).1
  lo_inter_top_collar : ∀ (m₀ : {x : X // F x = a}) (t : Set.Icc (0 : ℝ) (1 / 3))
    (m : {x : X // F x = b}),
    (lo.collarLoHomeo.symm (m₀, t)).1 = lo.topEmb m →
      t.1 = 1 / 3 ∧
      ∃ hm₀ : m₀ ∈ (⋃ p, T.attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ,
        m = (T.loFlow ⟨m₀, hm₀⟩).1
  lo_inter_top_H2 : ∀ (p : CritInStrip5D F a b) (m : {x : X // F x = b}) (q : ModelH2),
    lo.topEmb m = ((lo.h2Chart p).symm q).1 →
      ∃ hB : q.1 ∈ ModelBelt2, m = lo.belt2 p ⟨q.1, hB⟩
  collarLo_spread : ∀ (x : {x : X // F x = a}) (t : Set.Icc (0 : ℝ) (1 / 3)),
    |r_sm (lo.collarLoHomeo.symm (x, t)).1.1 - r_sm x.1| ≤ D.spreadBound
  h2_spread : ∀ (p : CritInStrip5D F a b) (q : ModelH2),
    |r_sm ((lo.h2Chart p).symm q).1.1 - r_sm p.1| ≤ D.spreadBound + 1 / 8

set_option maxHeartbeats 2400000 in
private lemma seam_flow_exact_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    {O : ObstacleAvoidingFlow5D D}
    (T : Morse2TrajectoriesData5D hF_sm hreg_b D O)
    (p : CritInStrip5D F a b) (q : ModelA2) :
    let z_s : X := h2MapX b D O p ⟨q.1, q.2.1⟩
    let x_a : {x : X // F x = a} := T.attach2Map p q
    a < F z_s ∧ F z_s ≤ b ∧
    (∀ N : ℕ, r_sm x_a.1 < slabCut (2 * N + 2) →
      (∀ τ ∈ Set.Icc 0 (F z_s - a), O.Φ_N N τ x_a.1 ∉ clObsSet D) ∧
      O.Φ_N N (F z_s - a) x_a.1 = z_s ∧
      (∀ τ ∈ Set.Ico 0 (F z_s - a), O.Φ_N N τ x_a.1 ∉ ⋃ p', Set.range (h2MapX b D O p'))) := by
  intro z_s x_a
  have hεp : 0 < D.ε p := D.ε_pos p
  let d := modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩
  have hd1_norm : ‖d.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp ((modelH2ToDiskCap_mem_ModelA2 one_pos ⟨q.1, q.2.1⟩).mpr q.2)
  have hd2_le : ‖d.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.2.2
  let r : ℝ := ‖d.2.1‖
  have hzA_eq : rawAttachPt D p q =
      (D.φ p).symm (prodEucIso 2 3 (Real.sqrt (D.ε p * (r ^ 2 + 1)) • d.1.1, Real.sqrt (D.ε p) • d.2.1)) := by
    unfold rawAttachPt stdHandle23HomeoModelH2Cap
    simp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm]
    rfl
  have hFzA : F (rawAttachPt D p q) = v - D.ε p := F_rawAttachPt D p q
  have hε1 : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
  have hε2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
  have hva_pos : a < v - D.ε p := by linarith [D.ε_pos p]
  have hFz_Icc : a ≤ F z_s ∧ F z_s ≤ b := chimneyPoint_F_mem_Icc hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2
  -- Split by `r ≤ 1/2` vs `1/2 < r ≤ 1`:
  by_cases hr_half : r ≤ 1 / 2
  · -- `r ≤ 1/2`: `z_s = rawAttachPt D p q`, `F z_s = v - D.ε p`!
    have hzs_eq : z_s = rawAttachPt D p q := by
      have hY' : radialStretch3 d.2.1 = d.2.1 := by unfold radialStretch3; rw [ite_eq_left hr_half]
      have hA1 : aMax ‖radialStretch3 d.2.1‖ = 1 := by rw [hY']; exact aMax_of_le_half hr_half
      have hY'_le1 : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 := by change ‖radialStretch3 d.2.1‖ ≤ 1; rw [hY']; linarith
      unfold z_s h2MapX
      rw [chimneyPoint_of_le_one D O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 hY'_le1]
      unfold rawAttachPt stdHandle23HomeoModelH2Cap
      simp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm]
      have hP : ((toChim ⟨q.1, q.2.1⟩).1,
          (⟨(toChim ⟨q.1, q.2.1⟩).2.1, mem_closedBall_zero_iff.mpr hY'_le1⟩ : unitDisk 3)) = d := by
        apply Prod.ext
        · apply Subtype.ext; change aMax ‖radialStretch3 d.2.1‖ • d.1.1 = d.1.1; rw [hA1, one_smul]
        · apply Subtype.ext; change radialStretch3 d.2.1 = d.2.1; exact hY'
      rw [hP]
    have hFzs : F z_s = v - D.ε p := by rw [hzs_eq]; exact hFzA
    refine ⟨by linarith, hFz_Icc.2, ?_⟩
    intro N hxN
    let M : ℕ := max N (D.slabOf p)
    have hzA_r : r_sm (rawAttachPt D p q) < slabCut (2 * M + 2) := by
      have hmem : rawAttachPt D p q ∈ rawHandle2 D p :=
        ⟨_, ⟨_, ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).2, rfl⟩, rfl⟩
      rcases rawHandle2_sub_halfBall D p hmem with ⟨u, hu, hu_eq⟩
      exact lt_of_lt_of_le (wallFreeSlabOn_lt_slabCut hδ_pos
        (D.BR_sub_slab p ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), hu_eq⟩))
        (hslab_mono.monotone (by omega))
    have hdn := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzA_r
    have hx_eq_M : x_a.1 = O.Φ_N M (a - (v - D.ε p)) (rawAttachPt D p q) := by
      dsimp only [x_a]; rw [T.attach2Map_val p q]
      exact O.Φ_ext_eq_N M (rawAttachPt D p q) (a - (v - D.ε p)) hzA_r
        (by rw [hFzA]; linarith) (by rw [hFzA]; linarith [D.ε_pos p])
        (by rw [hFzA]; linarith) (by rw [hFzA]; linarith)
        (fun s hs => by rw [Set.uIcc_of_ge hdn.1] at hs; exact fun h => hdn.2.1 s hs (obsSet_subset_clObsSet D h))
        _ Set.right_mem_uIcc
    have hav_M : ∀ τ ∈ Set.Icc 0 (v - D.ε p - a), O.Φ_N M τ x_a.1 ∉ clObsSet D := fun τ hτ => by
      rw [hx_eq_M, O.ΦN_add]
      exact hdn.2.1 (τ + (a - (v - D.ε p))) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hagree := O.agree_N M N x_a.1 (v - D.ε p - a)
      (lt_of_lt_of_le hxN (hslab_mono.monotone (by omega))) hxN
      (by rw [x_a.2]) (by rw [x_a.2]; linarith) (by rw [x_a.2]; linarith) (by rw [x_a.2]; linarith [D.ε_pos p])
      (fun s hs => by rw [Set.uIcc_of_le (by linarith)] at hs; exact fun h => hav_M s hs (obsSet_subset_clObsSet D h))
    refine ⟨fun τ hτ => ?_, ?_, fun τ hτ => ?_⟩
    · rw [hFzs] at hτ
      rw [← hagree τ (by rw [Set.uIcc_of_le (by linarith)]; exact hτ)]
      exact hav_M τ hτ
    · rw [hFzs, ← hagree (v - D.ε p - a) (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩),
        hx_eq_M, O.ΦN_add, show v - D.ε p - a + (a - (v - D.ε p)) = 0 by ring, O.ΦN_zero, hzs_eq]
    · rw [hFzs] at hτ
      rw [← hagree τ (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτ.1, hτ.2.le⟩), hx_eq_M, O.ΦN_add]
      rintro ⟨_, ⟨p', rfl⟩, q', hq'_eq⟩
      have hF_pt : F (O.Φ_N M (τ + (a - (v - D.ε p))) (rawAttachPt D p q)) = a + τ := by
        have htr := O.trap_N M (rawAttachPt D p q) (a - (v - D.ε p)) hzA_r
          (by rw [hFzA]; linarith) (by rw [hFzA]; linarith [D.ε_pos p])
          (by rw [hFzA]; linarith) (by rw [hFzA]; linarith)
          (fun s hs => by rw [Set.uIcc_of_ge hdn.1] at hs; exact fun h => hdn.2.1 s hs (obsSet_subset_clObsSet D h))
          (τ + (a - (v - D.ε p))) (by rw [Set.uIcc_of_ge hdn.1]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
        rw [htr.2.1, hFzA]; ring
      -- Can it be in `chimney p'`? Check `‖Y'‖ ≤ 1` (`rawHandle2 D p'`) vs `‖Y'‖ > 1`!
      let pr := toChim q'
      by_cases hY' : ‖pr.2.1‖ ≤ 1
      · have hmH : O.Φ_N M (τ + (a - (v - D.ε p))) (rawAttachPt D p q) ∈ rawHandle2 D p' :=
          hq'_eq ▸ chimneyPoint_mem_rawHandle2_of_le_one D O p' pr.1 pr.2 hY'
        by_cases hpp' : p' = p
        · subst hpp'
          exact hdn.2.2.2 (τ + (a - (v - D.ε p'))) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ hmH
        · exact hdn.2.2.1 (τ + (a - (v - D.ε p))) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ p' hpp' hmH
      · push Not at hY'
        -- Wait: if `O.Φ_N M s (rawAttachPt D p q) = chimneyPoint p' pr.1 pr.2` with `‖pr.2‖ > 1`,
        -- flowing DOWN from `chimneyPoint p' pr.1 pr.2` by `(‖pr.2‖ - 1) * (b - F z')` hits `rawTubePt D p' ∈ rawHandle2 D p'`
        -- at a time strictly LESS than `s` (hence STILL in `[a - (v - ε), 0)`), contradicting `hdn.2.2`!
        let M' : ℕ := max M (D.slabOf p')
        have hs' := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
          O p' pr.1 pr.2 hY'.le (N := M') (by omega)
        let θ' : unitSphere 3 := ⟨(1 / ‖pr.2.1‖) • pr.2.1, by
          rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
        let w' : Metric.closedBall (0 : Euc 2) 2 :=
          ⟨pr.1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp pr.1.2])⟩
        let z' := rawTubePt D p' w' θ'
        let τ' := (‖pr.2.1‖ - 1) * (b - F z')
        have hFz'_Icc := F_rawTubePt_mem_Icc D p' w' θ'
        have hτ'_pos : 0 < τ' := by
          have hFz'_lt : F z' < b := by
            have hFz' := F_rawTubePt D p' w' θ'
            have hε2' : D.ε p' ≤ (b - v) / 4000 := (D.ε_le_gap p').trans (by linarith [min_le_right (v - a) (b - v)])
            nlinarith only [hFz', hε2', sq_nonneg ‖w'.1‖, D.ε_pos p', hvb]
          exact mul_pos (by linarith) (by linarith)
        have hagree' := O.agree_N M M' (rawAttachPt D p q) (a - (v - D.ε p)) hzA_r
          (lt_of_lt_of_le hzA_r (hslab_mono.monotone (by omega)))
          (by rw [hFzA]; linarith) (by rw [hFzA]; linarith [D.ε_pos p])
          (by rw [hFzA]; linarith) (by rw [hFzA]; linarith)
          (fun s hs => by rw [Set.uIcc_of_ge hdn.1] at hs; exact fun h => hdn.2.1 s hs (obsSet_subset_clObsSet D h))
        have hEqM' : O.Φ_N M' (τ + (a - (v - D.ε p))) (rawAttachPt D p q) = O.Φ_N M' τ' z' := by
          rw [← hagree' _ (by rw [Set.uIcc_of_ge hdn.1]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩),
            ← hq'_eq]
          exact hs'.1
        have hz'_eq : z' = O.Φ_N M' (τ + (a - (v - D.ε p)) - τ') (rawAttachPt D p q) := by
          have h1 := congrArg (O.Φ_N M' (-τ')) hEqM'
          rw [O.ΦN_add, O.ΦN_add, neg_add_cancel, O.ΦN_zero] at h1
          rw [← h1]; congr 1; ring
        have hFz'_eq : F z' = a + τ - τ' := by
          have h1 := hs'.2.1; change F (h2MapX b D O p' q') = F z' + τ' at h1
          rw [hq'_eq, hF_pt] at h1; linarith
        have htime_ge : a - (v - D.ε p) ≤ τ + (a - (v - D.ε p)) - τ' := by linarith [hFz'_Icc.1]
        have htime_lt : τ + (a - (v - D.ε p)) - τ' < 0 := by linarith [hτ.2]
        have hz'_in_H : z' ∈ rawHandle2 D p' := by
          have hY1 : ‖(⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ : Metric.closedBall (0 : Euc 3) 2).1‖ = 1 :=
            mem_sphere_zero_iff_norm.mp θ'.2
          have hz'_ch := chimneyPoint_eq_rawTubePt_of_norm_eq_one D O p' pr.1
            ⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ hY1
          have hz'_eq_ch : z' = chimneyPoint b D O p' pr.1
              ⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ := by
            rw [hz'_ch]
          rw [hz'_eq_ch]
          exact chimneyPoint_mem_rawHandle2_of_le_one D O p' pr.1 _ hY1.le
        have hzA_r' : r_sm (rawAttachPt D p q) < slabCut (2 * M' + 2) :=
          lt_of_lt_of_le hzA_r (hslab_mono.monotone (by omega))
        have hdn' := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzA_r'
        by_cases hpp' : p' = p
        · subst hpp'; exact hdn'.2.2.2 _ ⟨htime_ge, htime_lt⟩ (hz'_eq ▸ hz'_in_H)
        · exact hdn'.2.2.1 _ ⟨htime_ge, htime_lt.le⟩ p' hpp' (hz'_eq ▸ hz'_in_H)
  · -- `1/2 < r ≤ 1`: use `outer_attach_flowline_exact`!
    push Not at hr_half
    have hr_pos : 0 < r := by linarith
    let α : unitSphere 2 := ⟨d.1.1, mem_sphere_zero_iff_norm.mpr hd1_norm⟩
    let θ : unitSphere 3 := ⟨(1 / r) • d.2.1, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos hr_pos), one_div, inv_mul_cancel₀ hr_pos.ne']⟩
    have hd2_eq : d.2.1 = r • θ.1 := by
      dsimp only [θ]; rw [smul_smul, mul_one_div_cancel hr_pos.ne', one_smul]
    have hzs_F_ge : v - D.ε p ≤ F z_s := by
      unfold z_s h2MapX
      by_cases hY' : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ ≤ 1
      · exact (rawHandle2_F_bounds D p (chimneyPoint_mem_rawHandle2_of_le_one D O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 hY')).1
      · push Not at hY'
        have hs := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
          O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 hY'.le (N := D.slabOf p) (by omega)
        rw [hs.2.1]
        let θ' : unitSphere 3 := ⟨(1 / ‖(toChim ⟨q.1, q.2.1⟩).2.1‖) • (toChim ⟨q.1, q.2.1⟩).2.1, by
          rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
        let w' : Metric.closedBall (0 : Euc 2) 2 :=
          ⟨(toChim ⟨q.1, q.2.1⟩).1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (toChim ⟨q.1, q.2.1⟩).1.2])⟩
        have hFz := F_rawTubePt D p w' θ'
        have hw1 : ‖w'.1‖ ≤ 1 := mem_closedBall_zero_iff.mp (toChim ⟨q.1, q.2.1⟩).1.2
        have hwsq : ‖w'.1‖ ^ 2 ≤ 1 := by nlinarith only [hw1, norm_nonneg w'.1]
        nlinarith only [hFz, hwsq, hs.2.2.1, D.ε_pos p]
    refine ⟨by linarith, hFz_Icc.2, ?_⟩
    intro N hxN
    let M : ℕ := max N (D.slabOf p)
    have hout := outer_attach_flowline_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
      O p α θ hr_half.le hd2_le (N := M) (by omega)
    have hzA_eq' : rawAttachPt D p q =
        (D.φ p).symm (prodEucIso 2 3 (Real.sqrt (D.ε p * (r ^ 2 + 1)) • α.1, Real.sqrt (D.ε p) • (r • θ.1))) := by
      rw [hzA_eq, hd2_eq]
    have hdn := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q
      (hzA_eq'.symm ▸ hout.2.2.1)
    have hx_eq_M : x_a.1 = O.Φ_N M (a - (v - D.ε p)) (rawAttachPt D p q) := by
      dsimp only [x_a]; rw [T.attach2Map_val p q]
      exact O.Φ_ext_eq_N M (rawAttachPt D p q) (a - (v - D.ε p)) (hzA_eq'.symm ▸ hout.2.2.1)
        (by rw [hFzA]; linarith) (by rw [hFzA]; linarith [D.ε_pos p])
        (by rw [hFzA]; linarith) (by rw [hFzA]; linarith)
        (fun s hs => by rw [Set.uIcc_of_ge hdn.1] at hs; exact fun h => hdn.2.1 s hs (obsSet_subset_clObsSet D h))
        _ Set.right_mem_uIcc
    -- Full flowline from `x_a` to `b` avoids `clObsSet D`!
    have hav_full_M : ∀ τ ∈ Set.Icc 0 (b - a), O.Φ_N M τ x_a.1 ∉ clObsSet D := fun τ hτ => by
      rw [hx_eq_M, O.ΦN_add]
      by_cases hle : τ + (a - (v - D.ε p)) ≤ 0
      · exact hdn.2.1 _ ⟨by linarith [hτ.1], hle⟩
      · push Not at hle
        rw [hzA_eq']
        exact hout.2.2.2.2.2.2 _ ⟨hle.le, by linarith [hτ.2]⟩
    -- Show `O.Φ_N M (F z_s - (v - D.ε p)) (rawAttachPt D p q) = z_s`!
    have hzs_on_flow : O.Φ_N M (F z_s - (v - D.ε p)) (rawAttachPt D p q) = z_s := by
      have hY'_norm : ‖radialStretch3 d.2.1‖ = 3 * r - 1 := by
        rw [norm_radialStretch3]; unfold cSeam; rw [ite_eq_right (not_le.mpr hr_half)]
      have hY'_eq : radialStretch3 d.2.1 = (3 * r - 1) • θ.1 := by
        unfold radialStretch3; rw [ite_eq_right (not_le.mpr hr_half)]
        dsimp only [θ]; rw [smul_smul]; congr 1
        have hr_def : ‖d.2.1‖ = r := rfl
        rw [hr_def]; field_simp [hr_pos.ne']
      by_cases hr23 : r ≤ 2 / 3
      · -- `3*r - 1 ∈ (1/2, 1]`: `z_s` is inside `rawHandle2 D p`, direct from `hout.2.2.2.2.2.1`!
        have hc1 : r ≤ 3 * r - 1 := by linarith
        have hc2 : 3 * r - 1 ≤ 1 := by linarith
        have hev := hout.2.2.2.2.2.1 (3 * r - 1) hc1 hc2
        have hzs_match : z_s = (D.φ p).symm (prodEucIso 2 3
            (Real.sqrt (D.ε p * ((3 * r - 1) ^ 2 + 1)) •
              (((r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1))) • α.1),
             Real.sqrt (D.ε p) • ((3 * r - 1) • θ.1))) := by
          have hY'_le1 : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 := by change ‖radialStretch3 d.2.1‖ ≤ 1; rw [hY'_norm]; linarith
          unfold z_s h2MapX
          rw [chimneyPoint_of_le_one D O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 hY'_le1]
          apply congrArg (fun z => (D.φ p).symm (prodEucIso 2 3 z))
          change (Real.sqrt (D.ε p * (‖radialStretch3 d.2.1‖ ^ 2 + 1)) • (aMax ‖radialStretch3 d.2.1‖ • d.1.1),
            Real.sqrt (D.ε p) • radialStretch3 d.2.1) = _
          have ha_eq : aMax (3 * r - 1) = (r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1)) := by
            unfold aMax
            rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
            have hs : (3 * r - 1 + 1) / 3 = r := by ring
            rw [hs]
          rw [hY'_norm, hY'_eq, ha_eq]
        rw [hzs_match, hzA_eq']
        exact hev.2.2
      · -- `2/3 < r ≤ 1`: `3*r - 1 ∈ (1, 2]`, `z_s` is in the chimney above `zTop = O.Φ_N M tMid zA`!
        push Not at hr23
        have hY'_gt1 : 1 < ‖radialStretch3 d.2.1‖ := by rw [hY'_norm]; linarith
        have hs_chim := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
          O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 hY'_gt1.le (N := M) (by omega)
        let wTop : Metric.closedBall (0 : Euc 2) 2 :=
          ⟨rhoBelt r • α.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (rhoBelt_nonneg hr_pos.le), mem_sphere_zero_iff_norm.mp α.2, mul_one]
            linarith [rhoBelt_le_one hr_pos.le hd2_le]⟩
        have ha_eq : aMax (3 * r - 1) = rhoBelt r := (rhoBelt_eq_aMax hr23.le).symm
        have hθ_match : (⟨(1 / ‖(toChim ⟨q.1, q.2.1⟩).2.1‖) • (toChim ⟨q.1, q.2.1⟩).2.1, by
            rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos one_pos (by change 0 < ‖radialStretch3 d.2.1‖; linarith)),
              one_div, inv_mul_cancel₀ (by change ‖radialStretch3 d.2.1‖ ≠ 0; linarith)]⟩ : unitSphere 3) = θ := by
          apply Subtype.ext; change (1 / ‖radialStretch3 d.2.1‖) • radialStretch3 d.2.1 = θ.1
          rw [hY'_norm, hY'_eq, smul_smul, one_div_mul_cancel (by linarith), one_smul]
        have hw_match : (⟨(toChim ⟨q.1, q.2.1⟩).1.1, mem_closedBall_zero_iff.mpr
            (by linarith [mem_closedBall_zero_iff.mp (toChim ⟨q.1, q.2.1⟩).1.2])⟩ :
            Metric.closedBall (0 : Euc 2) 2) = wTop := by
          apply Subtype.ext; change aMax ‖radialStretch3 d.2.1‖ • d.1.1 = rhoBelt r • α.1
          rw [hY'_norm, ha_eq]
        have hnorm_sub : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ - 1 = 3 * r - 2 := by
          change ‖radialStretch3 d.2.1‖ - 1 = 3 * r - 2; rw [hY'_norm]; ring
        have hzs_eq_Φ : z_s = O.Φ_N M ((3 * r - 2) * (b - F (rawTubePt D p wTop θ))) (rawTubePt D p wTop θ) := by
          change chimneyPoint b D O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 = _
          rw [hs_chim.1, hnorm_sub, hθ_match, hw_match]
        have hFzs_eq : F z_s = F (rawTubePt D p wTop θ) + (3 * r - 2) * (b - F (rawTubePt D p wTop θ)) := by
          have h1 := hs_chim.2.1
          change F z_s = _ at h1
          rwa [hnorm_sub, hθ_match, hw_match] at h1
        calc O.Φ_N M (F z_s - (v - D.ε p)) (rawAttachPt D p q)
            = O.Φ_N M (((3 * r - 2) * (b - F (rawTubePt D p wTop θ))) +
                (F (rawTubePt D p wTop θ) - (v - D.ε p))) (rawAttachPt D p q) := by
              rw [hFzs_eq]; congr 1; ring
          _ = O.Φ_N M ((3 * r - 2) * (b - F (rawTubePt D p wTop θ)))
                (O.Φ_N M (F (rawTubePt D p wTop θ) - (v - D.ε p)) (rawAttachPt D p q)) :=
              (O.ΦN_add _ _ _ _).symm
          _ = z_s := by rw [hzA_eq', hout.2.2.2.2.1, ← hzs_eq_Φ]
    have hagree := O.agree_N M N x_a.1 (b - a)
      (lt_of_lt_of_le hxN (hslab_mono.monotone (by omega))) hxN
      (by rw [x_a.2]) (by rw [x_a.2]; linarith) (by rw [x_a.2]; linarith) (by rw [x_a.2]; linarith)
      (fun s hs => by rw [Set.uIcc_of_le (by linarith)] at hs; exact fun h => hav_full_M s hs (obsSet_subset_clObsSet D h))
    refine ⟨fun τ hτ => ?_, ?_, fun τ hτ => ?_⟩
    · rw [← hagree τ (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτ.1, hτ.2.trans (by linarith)⟩)]
      exact hav_full_M τ ⟨hτ.1, hτ.2.trans (by linarith)⟩
    · rw [← hagree (F z_s - a) (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩),
        hx_eq_M, O.ΦN_add, show F z_s - a + (a - (v - D.ε p)) = F z_s - (v - D.ε p) by ring]
      exact hzs_on_flow
    · -- Show `O.Φ_N N τ x_a.1 ∉ ⋃ p', Set.range (h2Map p')` for `0 ≤ τ < F z_s - a`!
      rw [← hagree τ (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτ.1, hτ.2.le.trans (by linarith)⟩)]
      rintro ⟨_, ⟨p', rfl⟩, q', hq'_eq⟩
      have hF_τ : F (O.Φ_N M τ x_a.1) = a + τ := by
        have htr := O.trap_N M x_a.1 (b - a) (lt_of_lt_of_le hxN (hslab_mono.monotone (by omega)))
          (by rw [x_a.2]) (by rw [x_a.2]; linarith) (by rw [x_a.2]; linarith) (by rw [x_a.2]; linarith)
          (fun s hs => by rw [Set.uIcc_of_le (by linarith)] at hs; exact fun h => hav_full_M s hs (obsSet_subset_clObsSet D h))
          τ (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτ.1, hτ.2.le.trans (by linarith)⟩)
        rw [htr.2.1, x_a.2]
      -- Case A: `a + τ < v - D.ε p`: same backward argument as `r ≤ 1/2`!
      -- Case B: `v - D.ε p ≤ a + τ < F z_s`: `O.Φ_N M τ x_a.1` is ALREADY in `chimney p` with `‖X'‖ > aMax ‖Y'‖`!
      by_cases hlt_v : a + τ < v - D.ε p
      · -- Below `v - D.ε p`: same contradiction with `hdn`!
        rw [hx_eq_M, O.ΦN_add] at hq'_eq
        let pr := toChim q'
        by_cases hY' : ‖pr.2.1‖ ≤ 1
        · have hmH : O.Φ_N M (τ + (a - (v - D.ε p))) (rawAttachPt D p q) ∈ rawHandle2 D p' :=
            hq'_eq ▸ chimneyPoint_mem_rawHandle2_of_le_one D O p' pr.1 pr.2 hY'
          by_cases hpp' : p' = p
          · subst hpp'; exact hdn.2.2.2 _ ⟨by linarith [hτ.1], by linarith⟩ hmH
          · exact hdn.2.2.1 _ ⟨by linarith [hτ.1], by linarith⟩ p' hpp' hmH
        · push Not at hY'
          let M' : ℕ := max M (D.slabOf p')
          have hs' := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
            O p' pr.1 pr.2 hY'.le (N := M') (by omega)
          let θ' : unitSphere 3 := ⟨(1 / ‖pr.2.1‖) • pr.2.1, by
            rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
          let w' : Metric.closedBall (0 : Euc 2) 2 :=
            ⟨pr.1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp pr.1.2])⟩
          let z' := rawTubePt D p' w' θ'
          let τ' := (‖pr.2.1‖ - 1) * (b - F z')
          have hFz'_Icc := F_rawTubePt_mem_Icc D p' w' θ'
          have hτ'_pos : 0 < τ' := by
            have hFz'_lt : F z' < b := by
              have hFz' := F_rawTubePt D p' w' θ'
              have hε2' : D.ε p' ≤ (b - v) / 4000 := (D.ε_le_gap p').trans (by linarith [min_le_right (v - a) (b - v)])
              nlinarith only [hFz', hε2', sq_nonneg ‖w'.1‖, D.ε_pos p', hvb]
            exact mul_pos (by linarith) (by linarith)
          have hagree' := O.agree_N M M' (rawAttachPt D p q) (a - (v - D.ε p)) (hzA_eq'.symm ▸ hout.2.2.1)
            (lt_of_lt_of_le (hzA_eq'.symm ▸ hout.2.2.1) (hslab_mono.monotone (by omega)))
            (by rw [hFzA]; linarith) (by rw [hFzA]; linarith [D.ε_pos p])
            (by rw [hFzA]; linarith) (by rw [hFzA]; linarith)
            (fun s hs => by rw [Set.uIcc_of_ge hdn.1] at hs; exact fun h => hdn.2.1 s hs (obsSet_subset_clObsSet D h))
          have hEqM' : O.Φ_N M' (τ + (a - (v - D.ε p))) (rawAttachPt D p q) = O.Φ_N M' τ' z' := by
            rw [← hagree' _ (by rw [Set.uIcc_of_ge hdn.1]; exact ⟨by linarith [hτ.1], by linarith⟩), ← hq'_eq]
            exact hs'.1
          have hz'_eq : z' = O.Φ_N M' (τ + (a - (v - D.ε p)) - τ') (rawAttachPt D p q) := by
            have h1 := congrArg (O.Φ_N M' (-τ')) hEqM'
            rw [O.ΦN_add, O.ΦN_add, neg_add_cancel, O.ΦN_zero] at h1
            rw [← h1]; congr 1; ring
          have hFz'_eq : F z' = a + τ - τ' := by
            have h1 := hs'.2.1; change F (h2MapX b D O p' q') = F z' + τ' at h1
            rw [← O.ΦN_add, ← hx_eq_M] at hq'_eq
            rw [hq'_eq, hF_τ] at h1; linarith
          have hz'_in_H : z' ∈ rawHandle2 D p' := by
            have hY1 : ‖(⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ : Metric.closedBall (0 : Euc 3) 2).1‖ = 1 :=
              mem_sphere_zero_iff_norm.mp θ'.2
            have hz'_ch := chimneyPoint_eq_rawTubePt_of_norm_eq_one D O p' pr.1
              ⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ hY1
            have hz'_eq_ch : z' = chimneyPoint b D O p' pr.1
                ⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ := by
              rw [hz'_ch]
            rw [hz'_eq_ch]
            exact chimneyPoint_mem_rawHandle2_of_le_one D O p' pr.1 _ hY1.le
          have hzA_r' : r_sm (rawAttachPt D p q) < slabCut (2 * M' + 2) :=
            lt_of_lt_of_le (hzA_eq'.symm ▸ hout.2.2.1) (hslab_mono.monotone (by omega))
          have hdn' := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzA_r'
          by_cases hpp' : p' = p
          · subst hpp'; exact hdn'.2.2.2 _ ⟨by linarith [hFz'_Icc.1], by linarith⟩ (hz'_eq ▸ hz'_in_H)
          · exact hdn'.2.2.1 _ ⟨by linarith [hFz'_Icc.1], by linarith⟩ p' hpp' (hz'_eq ▸ hz'_in_H)
      · -- `v - D.ε p ≤ a + τ < F z_s`: show `O.Φ_N M τ x_a.1 = chimneyPoint b D O p X_t Y_t` with `aMax ‖Y_t‖ < ‖X_t‖`!
        push Not at hlt_v
        let s_t : ℝ := a + τ - (v - D.ε p)
        have hst_nn : 0 ≤ s_t := by linarith
        have hst_lt : s_t < F z_s - (v - D.ε p) := by linarith [hτ.2]
        have hpt_eq : O.Φ_N M τ x_a.1 = O.Φ_N M s_t (rawAttachPt D p q) := by
          rw [hx_eq_M, O.ΦN_add]; congr 1; dsimp only [s_t]; ring
        -- Express `O.Φ_N M s_t (rawAttachPt D p q)` explicitly as `chimneyPoint b D O p X_t Y_t` with `‖X_t‖ > aMax ‖Y_t‖`!
        have hex_chim : ∃ (X_t : unitDisk 2) (Y_t : Metric.closedBall (0 : Euc 3) 2),
            O.Φ_N M τ x_a.1 = chimneyPoint b D O p X_t Y_t ∧ aMax ‖Y_t.1‖ < ‖X_t.1‖ := by
          let wTop : Metric.closedBall (0 : Euc 2) 2 :=
            ⟨rhoBelt r • α.1, by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (rhoBelt_nonneg hr_pos.le), mem_sphere_zero_iff_norm.mp α.2, mul_one]
              linarith [rhoBelt_le_one hr_pos.le hd2_le]⟩
          let zTop := rawTubePt D p wTop θ
          let tMid : ℝ := F zTop - (v - D.ε p)
          by_cases hs_le : s_t ≤ tMid
          · -- Inside `rawHandle2 D p`: find `c ∈ [r, 1]` with `F zc = a + τ` via closed-form root of `ε c² - Δ c - ε r²(r²+1) = 0`!
            let Δ : ℝ := (a + τ - v) / D.ε p
            let disc : ℝ := Δ ^ 2 + 4 * r ^ 2 * (r ^ 2 + 1)
            have hdisc_pos : 0 < disc := by dsimp only [disc]; positivity
            let c2 : ℝ := (Δ + Real.sqrt disc) / 2
            have hΔ_ge : -1 ≤ Δ := by dsimp only [Δ]; rw [le_div_iff₀ (D.ε_pos p)]; linarith
            have hFzTop : F zTop = v + D.ε p * (1 - r ^ 2 * (r ^ 2 + 1)) := by
              dsimp only [zTop]; rw [F_rawTubePt D p wTop θ]
              have hw_sq : ‖wTop.1‖ ^ 2 = rhoBelt r ^ 2 := by
                dsimp only [wTop]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rhoBelt_nonneg hr_pos.le),
                  mem_sphere_zero_iff_norm.mp α.2, mul_one]
              rw [hw_sq]; have hrb := two_mul_rhoBelt_sq r; linear_combination -D.ε p * hrb
            have hΔ_le : Δ ≤ 1 - r ^ 2 * (r ^ 2 + 1) := by
              dsimp only [Δ]; rw [div_le_iff₀ (D.ε_pos p)]
              dsimp only [s_t, tMid] at hs_le; linarith
            have hc2_ge : r ^ 2 ≤ c2 := by
              dsimp only [c2]
              have h1 : 2 * r ^ 2 - Δ ≤ Real.sqrt disc := by
                have hsq : (2 * r ^ 2 - Δ) ^ 2 ≤ disc := by dsimp only [disc]; nlinarith only [hΔ_ge, sq_nonneg r]
                nlinarith only [hsq, Real.sqrt_nonneg disc, Real.sq_sqrt hdisc_pos.le]
              linarith
            have hc2_le : c2 ≤ 1 := by
              dsimp only [c2]
              have h1 : Real.sqrt disc ≤ 2 - Δ := by
                have h2Δ : 0 ≤ 2 - Δ := by nlinarith only [hΔ_le, sq_nonneg r]
                have hsq : disc ≤ (2 - Δ) ^ 2 := by dsimp only [disc]; nlinarith only [hΔ_le]
                nlinarith only [hsq, h2Δ, Real.sqrt_nonneg disc, Real.sq_sqrt hdisc_pos.le]
              linarith
            let c : ℝ := Real.sqrt c2
            have hc_sq : c ^ 2 = c2 := Real.sq_sqrt (by nlinarith only [hc2_ge, sq_nonneg r])
            have hc_ge_r : r ≤ c := by nlinarith only [hc2_ge, hr_pos, Real.sqrt_nonneg c2, hc_sq]
            have hc_le_1 : c ≤ 1 := by nlinarith only [hc2_le, Real.sqrt_nonneg c2, hc_sq]
            have hc_pos : 0 < c := by linarith
            have hc_quad : c2 ^ 2 - Δ * c2 - r ^ 2 * (r ^ 2 + 1) = 0 := by
              have hD : (2 * c2 - Δ) ^ 2 = disc := by dsimp only [c2]; rw [show 2 * ((Δ + Real.sqrt disc) / 2) - Δ = Real.sqrt disc by ring, Real.sq_sqrt hdisc_pos.le]
              dsimp only [disc] at hD; linear_combination hD / 4
            let ac : ℝ := (r / c) * Real.sqrt ((r ^ 2 + 1) / (c ^ 2 + 1))
            have hac_le1 : ac ≤ 1 := by
              have h1 : r / c ≤ 1 := (div_le_one hc_pos).mpr hc_ge_r
              have h2 : Real.sqrt ((r ^ 2 + 1) / (c ^ 2 + 1)) ≤ 1 := by
                rw [Real.sqrt_le_one, div_le_one (by positivity)]; nlinarith only [hc_ge_r, hr_pos, hc_pos]
              nlinarith only [h1, h2, div_nonneg hr_pos.le hc_pos.le, Real.sqrt_nonneg ((r ^ 2 + 1) / (c ^ 2 + 1))]
            have hev := hout.2.2.2.2.2.1 c hc_ge_r hc_le_1
            -- Verify `F zc = a + τ`!
            let zc := (D.φ p).symm (prodEucIso 2 3
              (Real.sqrt (D.ε p * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt (D.ε p) • (c • θ.1)))
            have huc_sq : ‖Real.sqrt (D.ε p * (c ^ 2 + 1)) • (ac • α.1)‖ ^ 2 = D.ε p * r ^ 2 * (r ^ 2 + 1) / c ^ 2 := by
              have hsq1 : Real.sqrt (D.ε p * (c ^ 2 + 1)) ^ 2 = D.ε p * (c ^ 2 + 1) :=
                Real.sq_sqrt (mul_nonneg hεp.le (by positivity))
              have hsq2 : Real.sqrt ((r ^ 2 + 1) / (c ^ 2 + 1)) ^ 2 = (r ^ 2 + 1) / (c ^ 2 + 1) :=
                Real.sq_sqrt (div_nonneg (by positivity) (by positivity))
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (mul_nonneg (div_nonneg hr_pos.le hc_pos.le) (Real.sqrt_nonneg _)),
                mem_sphere_zero_iff_norm.mp α.2, mul_one, mul_pow, hsq1]
              change D.ε p * (c ^ 2 + 1) * ((r / c) * Real.sqrt ((r ^ 2 + 1) / (c ^ 2 + 1))) ^ 2 = _
              rw [mul_pow, hsq2]
              field_simp [hc_pos.ne', (show c ^ 2 + 1 ≠ 0 by positivity)]
            have hvc_sq : ‖Real.sqrt (D.ε p) • (c • θ.1)‖ ^ 2 = D.ε p * c ^ 2 := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hc_pos.le,
                mem_sphere_zero_iff_norm.mp θ.2, mul_one, mul_pow, Real.sq_sqrt (D.ε_pos p).le]
            have hyc_tgt : prodEucIso 2 3 (Real.sqrt (D.ε p * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt (D.ε p) • (c • θ.1)) ∈ (D.φ p).target := by
              have hnsq : ‖prodEucIso 2 3 (Real.sqrt (D.ε p * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt (D.ε p) • (c • θ.1))‖ ^ 2 ≤ 3 * D.ε p := by
                rw [prodEucIso_norm_sq, huc_sq, hvc_sq]
                have h1 : D.ε p * r ^ 2 * (r ^ 2 + 1) / c ^ 2 ≤ D.ε p * (r ^ 2 + 1) := by
                  rw [div_le_iff₀ (by positivity)]
                  have hrc : r ^ 2 ≤ c ^ 2 := by nlinarith only [hc_ge_r, hr_pos]
                  have hpos : 0 ≤ D.ε p * (r ^ 2 + 1) := by positivity
                  nlinarith only [hrc, hpos]
                have hr2_le : r ^ 2 ≤ 1 := by nlinarith only [hr_pos, hd2_le]
                have hc2_le : c ^ 2 ≤ 1 := by nlinarith only [hc_pos, hc_le_1]
                nlinarith only [h1, D.ε_pos p, hr2_le, hc2_le]
              exact D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; nlinarith only [hnsq, D.ε_le_R p, D.R_pos p, D.ε_pos p, norm_nonneg (prodEucIso 2 3 (Real.sqrt (D.ε p * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt (D.ε p) • (c • θ.1)))]))
            have hFzc : F zc = a + τ := by
              have h1 : F zc = v - D.ε p * r ^ 2 * (r ^ 2 + 1) / c ^ 2 + D.ε p * c ^ 2 := by
                dsimp only [zc]; rw [D.φ_quad p _ hyc_tgt, morseQuad_prodEucIso_23]
                unfold morseModel; rw [huc_sq, hvc_sq]; ring
              rw [h1, hc_sq]
              have h2 : c2 - r ^ 2 * (r ^ 2 + 1) / c2 = Δ := by
                have hc2_pos : 0 < c2 := by nlinarith
                field_simp [hc2_pos.ne']; linarith
              have h3 : D.ε p * (c2 - r ^ 2 * (r ^ 2 + 1) / c2) = a + τ - v := by
                rw [h2]; dsimp only [Δ]; exact mul_div_cancel₀ _ (D.ε_pos p).ne'
              have h4 : D.ε p * r ^ 2 * (r ^ 2 + 1) / c2 = D.ε p * (r ^ 2 * (r ^ 2 + 1) / c2) := by ring
              linarith
            -- Show `c < 3 * r - 1` (since `F zc = a + τ < F z_s`)!
            have hc_lt_seam : c < 3 * r - 1 := by
              by_contra hge; push Not at hge
              -- If `3 * r - 1 ≤ c ≤ 1`, then `r ≤ 2/3` and `F z_s ≤ F zc = a + τ`, contradicting `a + τ < F z_s`!
              have hr23 : r ≤ 2 / 3 := by linarith
              have h3r_pos : 0 < 3 * r - 1 := by linarith
              have hY'_norm : ‖radialStretch3 d.2.1‖ = 3 * r - 1 := by
                rw [norm_radialStretch3]; unfold cSeam; rw [ite_eq_right (not_le.mpr hr_half)]
              have hY'_eq : radialStretch3 d.2.1 = (3 * r - 1) • θ.1 := by
                unfold radialStretch3; rw [ite_eq_right (not_le.mpr hr_half)]
                dsimp only [θ]; rw [smul_smul]; congr 1
                have hr_def : ‖d.2.1‖ = r := rfl
                rw [hr_def]; field_simp [hr_pos.ne']
              have hFzs_eq : F z_s = v - D.ε p * r ^ 2 * (r ^ 2 + 1) / (3 * r - 1) ^ 2 + D.ε p * (3 * r - 1) ^ 2 := by
                have hzs_match : z_s = (D.φ p).symm (prodEucIso 2 3
                    (Real.sqrt (D.ε p * ((3 * r - 1) ^ 2 + 1)) •
                      (((r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1))) • α.1),
                     Real.sqrt (D.ε p) • ((3 * r - 1) • θ.1))) := by
                  have hY'_le1 : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 := by change ‖radialStretch3 d.2.1‖ ≤ 1; rw [hY'_norm]; linarith
                  unfold z_s h2MapX
                  rw [chimneyPoint_of_le_one D O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 hY'_le1]
                  apply congrArg (fun z => (D.φ p).symm (prodEucIso 2 3 z))
                  change (Real.sqrt (D.ε p * (‖radialStretch3 d.2.1‖ ^ 2 + 1)) • (aMax ‖radialStretch3 d.2.1‖ • d.1.1),
                    Real.sqrt (D.ε p) • radialStretch3 d.2.1) = _
                  have ha_eq : aMax (3 * r - 1) = (r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1)) := by
                    unfold aMax; rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
                    rw [show (3 * r - 1 + 1) / 3 = r by ring]
                  rw [hY'_norm, hY'_eq, ha_eq]
                have hev_s := hout.2.2.2.2.2.1 (3 * r - 1) (by linarith) (by linarith)
                -- Compute `F z_s` directly from `D.φ_quad`!
                have hu_s : ‖Real.sqrt (D.ε p * ((3 * r - 1) ^ 2 + 1)) •
                    (((r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1))) • α.1)‖ ^ 2 =
                    D.ε p * r ^ 2 * (r ^ 2 + 1) / (3 * r - 1) ^ 2 := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                    abs_of_nonneg (Real.sqrt_nonneg _),
                    abs_of_nonneg (mul_nonneg (div_nonneg hr_pos.le (by linarith)) (Real.sqrt_nonneg _)),
                    mem_sphere_zero_iff_norm.mp α.2, mul_one, mul_pow, Real.sq_sqrt (by positivity),
                    mul_pow, Real.sq_sqrt (by positivity)]
                  field_simp [(show 3 * r - 1 ≠ 0 by linarith), (show (3 * r - 1) ^ 2 + 1 ≠ 0 by positivity)]
                have hv_s : ‖Real.sqrt (D.ε p) • ((3 * r - 1) • θ.1)‖ ^ 2 = D.ε p * (3 * r - 1) ^ 2 := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by linarith),
                    mem_sphere_zero_iff_norm.mp θ.2, mul_one, mul_pow, Real.sq_sqrt (D.ε_pos p).le]
                have hnsq_s : ‖prodEucIso 2 3 (Real.sqrt (D.ε p * ((3 * r - 1) ^ 2 + 1)) •
                    (((r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1))) • α.1),
                    Real.sqrt (D.ε p) • ((3 * r - 1) • θ.1))‖ ^ 2 ≤ 3 * D.ε p := by
                  rw [prodEucIso_norm_sq, hu_s, hv_s]
                  have h1 : D.ε p * r ^ 2 * (r ^ 2 + 1) / (3 * r - 1) ^ 2 ≤ D.ε p * (r ^ 2 + 1) := by
                    rw [div_le_iff₀ (by positivity)]
                    have hrr : r ^ 2 ≤ (3 * r - 1) ^ 2 := by nlinarith only [hr_half]
                    have hpos : 0 ≤ D.ε p * (r ^ 2 + 1) := by positivity
                    nlinarith only [hrr, hpos]
                  have hr2_le : r ^ 2 ≤ 1 := by nlinarith only [hr_pos, hd2_le]
                  have h3r_le : (3 * r - 1) ^ 2 ≤ 1 := by nlinarith only [hr_half, hr23]
                  nlinarith only [h1, D.ε_pos p, hr2_le, h3r_le]
                have htgt_s := D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; nlinarith only [hnsq_s, D.ε_le_R p, D.R_pos p, D.ε_pos p, norm_nonneg (prodEucIso 2 3 (Real.sqrt (D.ε p * ((3 * r - 1) ^ 2 + 1)) • (((r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1))) • α.1), Real.sqrt (D.ε p) • ((3 * r - 1) • θ.1)))]))
                rw [hzs_match, D.φ_quad p _ htgt_s, morseQuad_prodEucIso_23]
                unfold morseModel; rw [hu_s, hv_s]; ring
              have hFzc' : F zc = v - D.ε p * r ^ 2 * (r ^ 2 + 1) / c ^ 2 + D.ε p * c ^ 2 := by
                dsimp only [zc]; rw [D.φ_quad p _ hyc_tgt, morseQuad_prodEucIso_23]
                unfold morseModel; rw [huc_sq, hvc_sq]; ring
              have hinv_le : D.ε p * r ^ 2 * (r ^ 2 + 1) / c ^ 2 ≤ D.ε p * r ^ 2 * (r ^ 2 + 1) / (3 * r - 1) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hge, h3r_pos, hc_pos])
              have hcsq_ge : (3 * r - 1) ^ 2 ≤ c ^ 2 := by nlinarith only [hge, h3r_pos, hc_pos]
              nlinarith only [hFzc, hFzc', hFzs_eq, hinv_le, hcsq_ge, hτ.2, hεp]
            let X_t : unitDisk 2 := ⟨ac • α.1, by
              unfold unitDisk; rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg (div_nonneg hr_pos.le hc_pos.le) (Real.sqrt_nonneg _)),
                mem_sphere_zero_iff_norm.mp α.2, mul_one]; exact hac_le1⟩
            let Y_t : Metric.closedBall (0 : Euc 3) 2 := ⟨c • θ.1, by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_pos.le,
                mem_sphere_zero_iff_norm.mp θ.2, mul_one]; linarith⟩
            have hnYt : ‖Y_t.1‖ = c := by
              dsimp only [Y_t]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_pos.le,
                mem_sphere_zero_iff_norm.mp θ.2, mul_one]
            have hnXt : ‖X_t.1‖ = ac := by
              dsimp only [X_t]; rw [norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg (div_nonneg hr_pos.le hc_pos.le) (Real.sqrt_nonneg _)),
                mem_sphere_zero_iff_norm.mp α.2, mul_one]
            refine ⟨X_t, Y_t, ?_, ?_⟩
            · rw [hpt_eq, hzA_eq', show s_t = F zc - (v - D.ε p) by dsimp only [s_t]; linarith, hev.2.2]
              rw [chimneyPoint_of_le_one D O p X_t Y_t (by rw [hnYt]; exact hc_le_1)]
              apply congrArg (fun z => (D.φ p).symm (prodEucIso 2 3 z))
              change (Real.sqrt (D.ε p * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt (D.ε p) • (c • θ.1)) =
                (Real.sqrt (D.ε p * (‖Y_t.1‖ ^ 2 + 1)) • X_t.1, Real.sqrt (D.ε p) • Y_t.1)
              rw [hnYt]
            · rw [hnYt, hnXt]
              have h1 : (aMax c) ^ 2 * c ^ 2 * (c ^ 2 + 1) = ((c + 1) / 3) ^ 2 * (((c + 1) / 3) ^ 2 + 1) :=
                aMax_sq_mid (by linarith) hc_le_1
              have h2 : ac ^ 2 * c ^ 2 * (c ^ 2 + 1) = r ^ 2 * (r ^ 2 + 1) := by
                dsimp only [ac]; rw [mul_pow, Real.sq_sqrt (by positivity)]
                field_simp [hc_pos.ne', (show c ^ 2 + 1 ≠ 0 by positivity)]
              have hr_gt : (c + 1) / 3 < r := by linarith
              have hsq_lt : (aMax c) ^ 2 < ac ^ 2 := by
                have hsq1 : ((c + 1) / 3) ^ 2 < r ^ 2 := by nlinarith only [hr_gt, hc_pos]
                have hprod_lt : ((c + 1) / 3) ^ 2 * (((c + 1) / 3) ^ 2 + 1) < r ^ 2 * (r ^ 2 + 1) := by
                  nlinarith only [hsq1, sq_nonneg ((c + 1) / 3), sq_nonneg r]
                have hfac : 0 < c ^ 2 * (c ^ 2 + 1) := mul_pos (sq_pos_of_pos hc_pos) (by positivity)
                nlinarith only [h1, h2, hprod_lt, hfac]
              nlinarith only [hsq_lt, aMax_pos hc_pos.le,
                mul_nonneg (div_nonneg hr_pos.le hc_pos.le) (Real.sqrt_nonneg ((r ^ 2 + 1) / (c ^ 2 + 1)))]
          · -- `tMid < s_t`: strictly in the chimney above `zTop`!
            push Not at hs_le
            have hFzTop_lt : F zTop < b := by
              have hFz' := F_rawTubePt D p wTop θ
              have hε2' : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
              nlinarith only [hFz', hε2', sq_nonneg ‖wTop.1‖, D.ε_pos p, hvb]
            let c : ℝ := 1 + (a + τ - F zTop) / (b - F zTop)
            have hc_gt1 : 1 < c := by
              dsimp only [c]
              have hpos1 : 0 < a + τ - F zTop := by dsimp only [s_t, tMid] at hs_le; linarith
              have hpos2 : 0 < b - F zTop := by linarith
              linarith [div_pos hpos1 hpos2]
            have hc_le2 : c ≤ 2 := by
              dsimp only [c]; have : (a + τ - F zTop) / (b - F zTop) ≤ 1 :=
                (div_le_one (by linarith)).mpr (by linarith [hτ.2, hFz_Icc.2])
              linarith
            -- Check `c < 3 * r - 1`: since `a + τ < F z_s` and `F zTop < a + τ`, we MUST have `2/3 < r`!
            have hr23 : 2 / 3 < r := by
              by_contra hle; push Not at hle
              have hY'_norm : ‖radialStretch3 d.2.1‖ = 3 * r - 1 := by
                rw [norm_radialStretch3]; unfold cSeam; rw [ite_eq_right (not_le.mpr hr_half)]
              have hzs_le : F z_s ≤ F zTop := by
                have hev := hout.2.2.2.2.2.1 (3 * r - 1) (by linarith) (by linarith)
                have hzs_match : z_s = (D.φ p).symm (prodEucIso 2 3
                    (Real.sqrt (D.ε p * ((3 * r - 1) ^ 2 + 1)) •
                      (((r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1))) • α.1),
                     Real.sqrt (D.ε p) • ((3 * r - 1) • θ.1))) := by
                  have hY'_le1 : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 := by change ‖radialStretch3 d.2.1‖ ≤ 1; rw [hY'_norm]; linarith
                  unfold z_s h2MapX
                  rw [chimneyPoint_of_le_one D O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 hY'_le1]
                  apply congrArg (fun z => (D.φ p).symm (prodEucIso 2 3 z))
                  change (Real.sqrt (D.ε p * (‖radialStretch3 d.2.1‖ ^ 2 + 1)) • (aMax ‖radialStretch3 d.2.1‖ • d.1.1),
                    Real.sqrt (D.ε p) • radialStretch3 d.2.1) = _
                  have hY'_eq : radialStretch3 d.2.1 = (3 * r - 1) • θ.1 := by
                    unfold radialStretch3; rw [ite_eq_right (not_le.mpr hr_half)]
                    dsimp only [θ]; rw [smul_smul]; congr 1
                    have hr_def : ‖d.2.1‖ = r := rfl
                    rw [hr_def]; field_simp [hr_pos.ne']
                  have ha_eq : aMax (3 * r - 1) = (r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1)) := by
                    unfold aMax; rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
                    rw [show (3 * r - 1 + 1) / 3 = r by ring]
                  rw [hY'_norm, hY'_eq, ha_eq]
                rw [hzs_match]; dsimp only [tMid] at hev; linarith [hev.2.1]
              dsimp only [s_t, tMid] at hs_le; linarith [hτ.2]
            have hc_lt_seam : c < 3 * r - 1 := by
              have hY'_norm : ‖radialStretch3 d.2.1‖ = 3 * r - 1 := by
                rw [norm_radialStretch3]; unfold cSeam; rw [ite_eq_right (not_le.mpr hr_half)]
              have hY'_eq : radialStretch3 d.2.1 = (3 * r - 1) • θ.1 := by
                unfold radialStretch3; rw [ite_eq_right (not_le.mpr hr_half)]
                dsimp only [θ]; rw [smul_smul]; congr 1
                have hr_def : ‖d.2.1‖ = r := rfl
                rw [hr_def]; field_simp [hr_pos.ne']
              have hs_chim := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
                O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 (by change 1 ≤ ‖radialStretch3 d.2.1‖; rw [hY'_norm]; linarith) (N := M) (by omega)
              have hFzs_eq : F z_s = F zTop + (3 * r - 2) * (b - F zTop) := by
                have h1 := hs_chim.2.1
                have hθ_m : (⟨(1 / ‖(toChim ⟨q.1, q.2.1⟩).2.1‖) • (toChim ⟨q.1, q.2.1⟩).2.1, by
                    rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
                      abs_of_pos (div_pos one_pos (by change 0 < ‖radialStretch3 d.2.1‖; linarith)),
                      one_div, inv_mul_cancel₀ (by change ‖radialStretch3 d.2.1‖ ≠ 0; linarith)]⟩ : unitSphere 3) = θ := by
                  apply Subtype.ext; change (1 / ‖radialStretch3 d.2.1‖) • radialStretch3 d.2.1 = θ.1
                  rw [hY'_norm, hY'_eq, smul_smul, one_div_mul_cancel (by linarith), one_smul]
                have hw_m : (⟨(toChim ⟨q.1, q.2.1⟩).1.1, mem_closedBall_zero_iff.mpr
                    (by linarith [mem_closedBall_zero_iff.mp (toChim ⟨q.1, q.2.1⟩).1.2])⟩ :
                    Metric.closedBall (0 : Euc 2) 2) = wTop := by
                  apply Subtype.ext; change aMax ‖radialStretch3 d.2.1‖ • d.1.1 = rhoBelt r • α.1
                  rw [hY'_norm, ← rhoBelt_eq_aMax hr23.le]
                have hns : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ - 1 = 3 * r - 2 := by
                  change ‖radialStretch3 d.2.1‖ - 1 = 3 * r - 2; rw [hY'_norm]; ring
                change F z_s = _ at h1; rwa [hns, hθ_m, hw_m] at h1
              dsimp only [c]
              have hlt_div : (a + τ - F zTop) / (b - F zTop) < 3 * r - 2 := by
                rw [div_lt_iff₀ (by linarith)]; linarith [hτ.2]
              linarith
            let X_t : unitDisk 2 := ⟨rhoBelt r • α.1, by
              unfold unitDisk; rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (rhoBelt_nonneg hr_pos.le), mem_sphere_zero_iff_norm.mp α.2, mul_one]
              exact rhoBelt_le_one hr_pos.le hd2_le⟩
            let Y_t : Metric.closedBall (0 : Euc 3) 2 := ⟨c • θ.1, by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
                mem_sphere_zero_iff_norm.mp θ.2, mul_one]; exact hc_le2⟩
            have hnYt : ‖Y_t.1‖ = c := by
              dsimp only [Y_t]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
                mem_sphere_zero_iff_norm.mp θ.2, mul_one]
            have hnXt : ‖X_t.1‖ = rhoBelt r := by
              dsimp only [X_t]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rhoBelt_nonneg hr_pos.le),
                mem_sphere_zero_iff_norm.mp α.2, mul_one]
            have hs_t := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
              O p X_t Y_t (by rw [hnYt]; exact hc_gt1.le) (N := M) (by omega)
            refine ⟨X_t, Y_t, ?_, ?_⟩
            · rw [hs_t.1]
              have hθ_m : (⟨(1 / ‖Y_t.1‖) • Y_t.1, by
                  rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
                    abs_of_pos (div_pos one_pos (by rw [hnYt]; linarith)), one_div,
                    inv_mul_cancel₀ (by rw [hnYt]; linarith)]⟩ : unitSphere 3) = θ := by
                apply Subtype.ext; change (1 / ‖Y_t.1‖) • Y_t.1 = θ.1
                rw [hnYt]; dsimp only [Y_t]; rw [smul_smul, one_div_mul_cancel (by linarith), one_smul]
              have hw_m : (⟨X_t.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X_t.2])⟩ :
                  Metric.closedBall (0 : Euc 2) 2) = wTop := rfl
              have hmul : (‖Y_t.1‖ - 1) * (b - F zTop) = s_t - tMid := by
                rw [hnYt]; dsimp only [c, s_t, tMid]
                rw [add_sub_cancel_left, div_mul_cancel₀ _ (by linarith)]; ring
              rw [hθ_m, hw_m]; change O.Φ_N M τ x_a.1 = O.Φ_N M ((‖Y_t.1‖ - 1) * (b - F zTop)) zTop
              rw [hmul]; dsimp only [zTop]
              rw [← hout.2.2.2.2.1, O.ΦN_add, show s_t - tMid + (F (rawTubePt D p wTop θ) - (v - D.ε p)) = s_t by
                dsimp only [tMid, zTop]; ring, ← hzA_eq', hpt_eq]
            · rw [hnYt, hnXt]
              have h1 := aMax_sq_hi hc_gt1.le
              have h2 := two_mul_rhoBelt_sq r
              have hr_gt : (c + 1) / 3 < r := by linarith
              have hsq_lt : (aMax c) ^ 2 < rhoBelt r ^ 2 := by
                have hsq1 : ((c + 1) / 3) ^ 2 < r ^ 2 := by nlinarith only [hr_gt, hc_gt1]
                have hprod_lt : ((c + 1) / 3) ^ 2 * (((c + 1) / 3) ^ 2 + 1) < r ^ 2 * (r ^ 2 + 1) := by
                  nlinarith only [hsq1, sq_nonneg ((c + 1) / 3), sq_nonneg r]
                nlinarith only [h1, h2, hprod_lt]
              nlinarith only [hsq_lt, aMax_pos (by linarith : (0 : ℝ) ≤ c), rhoBelt_nonneg hr_pos.le]
        rcases hex_chim with ⟨X_t, Y_t, hXt_eq, hXt_gt⟩
        have hpp' : p' = p := by
          by_contra hne
          exact Set.disjoint_left.mp (disjoint_chimneyPoint hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb T hne)
            ⟨toChim q', hq'_eq⟩ ⟨(X_t, Y_t), hXt_eq.symm⟩
        subst hpp'
        have hq'_chim : chimneyPoint b D O p' (toChim q').1 (toChim q').2 =
            chimneyPoint b D O p' X_t Y_t := by
          have hdef : h2MapX b D O p' q' = chimneyPoint b D O p' (toChim q').1 (toChim q').2 := rfl
          exact hdef.symm.trans (hq'_eq.trans hXt_eq)
        have hpair : toChim q' = (X_t, Y_t) :=
          injective_chimneyPoint hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb T p' hq'_chim
        have hmem : (X_t, Y_t) ∈ Set.range toChim := ⟨q', hpair⟩
        exact not_le_of_gt hXt_gt ((mem_range_toChim X_t Y_t).mp hmem)

private lemma isOpen_intAttach_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    {O : ObstacleAvoidingFlow5D D}
    (T : Morse2TrajectoriesData5D hF_sm hreg_b D O)
    (p : CritInStrip5D F a b) :
    IsOpen (T.attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2}) := by
  rw [isOpen_iff_mem_nhds]
  rintro x₀ ⟨q₀, hq₀_nB, rfl⟩
  obtain ⟨Nx, hNx⟩ := hslab_unbdd (T.attach2Map p q₀).1
  let N : ℕ := max Nx (D.slabOf p)
  have hx₀_r : r_sm (T.attach2Map p q₀).1 < slabCut (2 * N + 2) :=
    lt_of_lt_of_le hNx (hslab_mono.monotone (by omega))
  have hzA_r : r_sm (rawAttachPt D p q₀) < slabCut (2 * N + 2) := by
    have hm : rawAttachPt D p q₀ ∈ rawHandle2 D p :=
      ⟨_, ⟨_, ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q₀.1, q₀.2.1⟩).2, rfl⟩, rfl⟩
    rcases rawHandle2_sub_halfBall D p hm with ⟨u, hu, hu_eq⟩
    exact lt_of_lt_of_le (wallFreeSlabOn_lt_slabCut hδ_pos
      (D.BR_sub_slab p ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), hu_eq⟩))
      (hslab_mono.monotone (by omega))
  have hdn₀ := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q₀ hzA_r
  have hFzA := F_rawAttachPt D p q₀
  have hε1 : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
  have hε2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
  have ht₀_pos : 0 < (v - D.ε p) - a := by linarith [D.ε_pos p]
  have hx₀_eq : (T.attach2Map p q₀).1 = O.Φ_N N (a - (v - D.ε p)) (rawAttachPt D p q₀) := by
    rw [T.attach2Map_val p q₀]
    exact O.Φ_ext_eq_N N (rawAttachPt D p q₀) (a - (v - D.ε p)) hzA_r
      (by rw [hFzA]; linarith) (by rw [hFzA]; linarith [D.ε_pos p])
      (by rw [hFzA]; linarith) (by rw [hFzA]; linarith)
      (fun s hs => by rw [Set.uIcc_of_ge hdn₀.1] at hs; exact fun h => hdn₀.2.1 s hs (obsSet_subset_clObsSet D h))
      _ Set.right_mem_uIcc
  -- By tube lemma on compact `[0, (v - ε) - a]`, an open neighborhood `V₁ ∋ x₀` avoids `clObsSet D`!
  have hΦ_av0 : ∀ τ ∈ Set.Icc 0 ((v - D.ε p) - a), O.Φ_N N τ (T.attach2Map p q₀).1 ∉ clObsSet D := fun τ hτ => by
    rw [hx₀_eq, O.ΦN_add]
    exact hdn₀.2.1 (τ + (a - (v - D.ε p))) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have htube : ∀ τ ∈ Set.Icc 0 ((v - D.ε p) - a),
      ∃ Uτ : Set ℝ, ∃ Vτ : Set {x : X // F x = a}, IsOpen Uτ ∧ IsOpen Vτ ∧ τ ∈ Uτ ∧ T.attach2Map p q₀ ∈ Vτ ∧
        ∀ s ∈ Uτ, ∀ x ∈ Vτ, O.Φ_N N s x.1 ∉ clObsSet D := fun τ hτ => by
    have hopen : IsOpen ((fun p' : ℝ × {x : X // F x = a} => O.Φ_N N p'.1 p'.2.1) ⁻¹' (clObsSet D)ᶜ) :=
      (isClosed_clObsSet hr_cont hslab_mono hslab_unbdd hδ_pos D).isOpen_compl.preimage
        ((O.ΦN_sm N).continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    obtain ⟨Uτ, Vτ, hUτ, hVτ, hmemU, hmemV, hsub⟩ :=
      isOpen_prod_iff.mp hopen τ (T.attach2Map p q₀) (hΦ_av0 τ hτ)
    exact ⟨Uτ, Vτ, hUτ, hVτ, hmemU, hmemV, fun s hs x hx => hsub (Set.mk_mem_prod hs hx)⟩
  choose Uτ Vτ hUτ_op hVτ_op hτU hxV hUV_av using htube
  obtain ⟨S_fin, hS_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun τ : Set.Icc 0 ((v - D.ε p) - a) => Uτ τ.1 τ.2)
    (fun τ => hUτ_op τ.1 τ.2)
    (fun τ hτ => Set.mem_iUnion.mpr ⟨⟨τ, hτ⟩, hτU τ hτ⟩)
  let V₁ : Set {x : X // F x = a} := {x : {x : X // F x = a} | r_sm x.1 < slabCut (2 * N + 2)} ∩
    ⋂ τ ∈ S_fin, Vτ τ.1 τ.2
  have hV₁_open : IsOpen V₁ :=
    (isOpen_lt (hr_cont.comp continuous_subtype_val) continuous_const).inter
      (isOpen_biInter_finset fun τ _ => hVτ_op τ.1 τ.2)
  have hx₀_V₁ : T.attach2Map p q₀ ∈ V₁ :=
    ⟨hx₀_r, Set.mem_iInter₂.mpr fun τ _ => hxV τ.1 τ.2⟩
  -- Open neighborhood `O_int` of `rawAttachPt D p q₀` in `X` where `‖v'‖² < D.ε p` inside `ball 0 (R/2)`!
  let O_euc : Set Euc5 := Metric.ball (0 : Euc5) (D.R p / 2) ∩
    {y : Euc5 | ‖((prodEucIso 2 3).symm y).2‖ ^ 2 < D.ε p}
  have hOeuc_open : IsOpen O_euc :=
    Metric.isOpen_ball.inter (isOpen_lt
      ((continuous_norm.comp (continuous_snd.comp (prodEucIso 2 3).symm.continuous)).pow 2) continuous_const)
  let O_X : Set X := (D.φ p).source ∩ (D.φ p) ⁻¹' O_euc
  have hOX_open : IsOpen O_X := (D.φ p).continuousOn.isOpen_inter_preimage (D.φ p).open_source hOeuc_open
  have hg_cont : Continuous (fun x : {x : X // F x = a} => O.Φ_N N ((v - D.ε p) - a) x.1) :=
    (O.ΦN_sm N).continuous.comp (continuous_const.prodMk continuous_subtype_val)
  let V : Set {x : X // F x = a} := V₁ ∩ (fun x : {x : X // F x = a} => O.Φ_N N ((v - D.ε p) - a) x.1) ⁻¹' O_X
  have hV_open : IsOpen V := hV₁_open.inter (hOX_open.preimage hg_cont)
  have hx₀_V : T.attach2Map p q₀ ∈ V := by
    refine ⟨hx₀_V₁, ?_⟩
    have hg0 : O.Φ_N N ((v - D.ε p) - a) (T.attach2Map p q₀).1 = rawAttachPt D p q₀ := by
      rw [hx₀_eq, O.ΦN_add, show v - D.ε p - a + (a - (v - D.ε p)) = 0 by ring, O.ΦN_zero]
    rw [Set.mem_preimage, hg0]
    let pt₀ := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q₀.1, q₀.2.1⟩
    have hpt₀_b : prodEucIso 2 3 pt₀.1 ∈ Metric.ball (0 : Euc5) (D.R p / 2) := by
      have h1 := stdHandle23_norm_sq_le (D.ε_pos p) pt₀.2
      rw [Metric.mem_ball, dist_zero_right]; nlinarith [D.ε_le_R p, D.R_pos p, norm_nonneg (prodEucIso 2 3 pt₀.1)]
    have hpt₀_tgt : prodEucIso 2 3 pt₀.1 ∈ (D.φ p).target :=
      D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hpt₀_b))
    refine ⟨(D.φ p).map_target hpt₀_tgt, ?_⟩
    change D.φ p ((D.φ p).symm (prodEucIso 2 3 pt₀.1)) ∈ O_euc
    rw [(D.φ p).right_inv hpt₀_tgt]
    refine ⟨hpt₀_b, ?_⟩
    change ‖((prodEucIso 2 3).symm (prodEucIso 2 3 pt₀.1)).2‖ ^ 2 < D.ε p
    rw [(prodEucIso 2 3).symm_apply_apply]
    have hle : ‖pt₀.1.2‖ ^ 2 ≤ D.ε p := pt₀.2.2
    refine lt_of_le_of_ne hle fun heq => hq₀_nB ?_
    have hb := (stdHandle23HomeoModelH2Cap_belt (D.ε_pos p) pt₀).mpr heq
    rwa [(stdHandle23HomeoModelH2Cap (D.ε_pos p)).apply_symm_apply] at hb
  refine Filter.mem_of_superset (hV_open.mem_nhds hx₀_V) fun x hxV => ?_
  have hav_x : ∀ τ ∈ Set.Icc 0 ((v - D.ε p) - a), O.Φ_N N τ x.1 ∉ clObsSet D := fun τ hτ => by
    obtain ⟨τ', hτ'S, hτU'⟩ := Set.mem_iUnion₂.mp (hS_cov hτ)
    exact hUV_av τ'.1 τ'.2 τ hτU' x (Set.mem_iInter₂.mp hxV.1.2 τ' hτ'S)
  have htr_x := O.trap_N N x.1 ((v - D.ε p) - a) hxV.1.1
    (by rw [x.2]) (by rw [x.2]; linarith) (by rw [x.2]; linarith) (by rw [x.2]; linarith [D.ε_pos p])
    (fun s hs => by rw [Set.uIcc_of_le ht₀_pos.le] at hs; exact fun h => hav_x s hs (obsSet_subset_clObsSet D h))
    ((v - D.ε p) - a) (by rw [Set.uIcc_of_le ht₀_pos.le]; exact ⟨ht₀_pos.le, le_rfl⟩)
  have hFg : F (O.Φ_N N ((v - D.ε p) - a) x.1) = v - D.ε p := by rw [htr_x.2.1, x.2]; ring
  set z := O.Φ_N N ((v - D.ε p) - a) x.1
  set y := D.φ p z
  set pt := (prodEucIso 2 3).symm y
  have hy_tgt : y ∈ (D.φ p).target :=
    D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hxV.2.2.1))
  have hz_symm : (D.φ p).symm (prodEucIso 2 3 pt) = z := by
    have : prodEucIso 2 3 pt = y := (prodEucIso 2 3).apply_symm_apply y
    rw [this]; exact (D.φ p).left_inv hxV.2.1
  have hmod_pt : morseModel 2 3 pt = -D.ε p := by
    have hqF := D.φ_quad p (prodEucIso 2 3 pt) (by rwa [(prodEucIso 2 3).apply_symm_apply])
    rw [hz_symm, hFg, morseQuad_prodEucIso_23] at hqF
    linarith
  have hpt_std : pt ∈ StdHandle23 (D.ε p) := ⟨by linarith, hxV.2.2.2.le⟩
  let q_x : ModelH2 := stdHandle23HomeoModelH2Cap (D.ε_pos p) ⟨pt, hpt_std⟩
  have hqx_A : q_x.1 ∈ ModelA2 := (stdHandle23HomeoModelH2Cap_attach (D.ε_pos p) ⟨pt, hpt_std⟩).mpr hmod_pt
  have hqx_nB : q_x.1 ∉ ModelBelt2 := fun hB => by
    have hEq := (stdHandle23HomeoModelH2Cap_belt (D.ε_pos p) ⟨pt, hpt_std⟩).mp hB
    exact ne_of_lt hxV.2.2.2 hEq
  refine ⟨⟨q_x.1, hqx_A⟩, hqx_nB, ?_⟩
  -- Show `T.attach2Map p ⟨q_x.1, hqx_A⟩ = x`!
  apply Subtype.ext
  have hraw_eq : rawAttachPt D p ⟨q_x.1, hqx_A⟩ = z := by
    unfold rawAttachPt
    have hsub : (⟨q_x.1, hqx_A.1⟩ : ModelH2) = q_x := Subtype.ext rfl
    rw [hsub, (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm_apply_apply]
    exact hz_symm
  have hzr : r_sm z < slabCut (2 * N + 2) := by
    have hz_H : z ∈ rawHandle2 D p := ⟨_, ⟨pt, hpt_std, rfl⟩, hz_symm⟩
    rcases rawHandle2_sub_halfBall D p hz_H with ⟨u, hu, hu_eq⟩
    exact lt_of_lt_of_le (wallFreeSlabOn_lt_slabCut hδ_pos
      (D.BR_sub_slab p ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), hu_eq⟩))
      (hslab_mono.monotone (by omega))
  have hdn_x := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p ⟨q_x.1, hqx_A⟩ (hraw_eq.symm ▸ hzr)
  rw [T.attach2Map_val p ⟨q_x.1, hqx_A⟩,
    O.Φ_ext_eq_N N (rawAttachPt D p ⟨q_x.1, hqx_A⟩) (a - (v - D.ε p)) (hraw_eq.symm ▸ hzr)
      (by rw [hraw_eq, hFg]; linarith) (by rw [hraw_eq, hFg]; linarith [D.ε_pos p])
      (by rw [hraw_eq, hFg]; linarith) (by rw [hraw_eq, hFg]; linarith)
      (fun s hs => by rw [Set.uIcc_of_ge hdn_x.1] at hs; exact fun h => hdn_x.2.1 s hs (obsSet_subset_clObsSet D h))
      _ Set.right_mem_uIcc,
    hraw_eq]
  dsimp only [z]; rw [O.ΦN_add, show a - (v - D.ε p) + (v - D.ε p - a) = 0 by ring, O.ΦN_zero]

set_option maxHeartbeats 400000 in
private lemma cover_lo_chimney_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    {O : ObstacleAvoidingFlow5D D}
    (T : Morse2TrajectoriesData5D hF_sm hreg_b D O)
    (p : CritInStrip5D F a b) (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2)
    {w : X} (hw_ch : chimneyPoint b D O p X' Y' = w) (hgt : aMax ‖Y'.1‖ < ‖X'.1‖) :
    ∃ (q_r : ModelA2) (N : ℕ),
      r_sm (T.attach2Map p q_r).1 < slabCut (2 * N + 2) ∧
      O.Φ_N N (F w - a) (T.attach2Map p q_r).1 = w ∧
      F w ≤ F (h2MapX b D O p ⟨q_r.1, q_r.2.1⟩) := by
  have hεp : 0 < D.ε p := D.ε_pos p
  have hX_le1 : ‖X'.1‖ ≤ 1 := mem_closedBall_zero_iff.mp X'.2
  have hY_le2 : ‖Y'.1‖ ≤ 2 := mem_closedBall_zero_iff.mp Y'.2
  have hY_gt_half : 1 / 2 < ‖Y'.1‖ := by
    by_contra hle; push Not at hle
    rw [aMax_of_le_half hle] at hgt; linarith
  have hX_pos : 0 < ‖X'.1‖ := lt_trans (aMax_pos (norm_nonneg Y'.1)) hgt
  have hY_pos : 0 < ‖Y'.1‖ := by linarith
  let α : unitSphere 2 := ⟨(1 / ‖X'.1‖) • X'.1, by
    rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos hX_pos), one_div, inv_mul_cancel₀ hX_pos.ne']⟩
  let θ : unitSphere 3 := ⟨(1 / ‖Y'.1‖) • Y'.1, by
    rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos hY_pos), one_div, inv_mul_cancel₀ hY_pos.ne']⟩
  -- Recover the exact flowline parameter `r ∈ ((‖Y'‖ + 1)/3, 1]` by solving `r²(r² + 1) = P`!
  let P_val : ℝ := if ‖Y'.1‖ ≤ 1 then ‖X'.1‖ ^ 2 * ‖Y'.1‖ ^ 2 * (‖Y'.1‖ ^ 2 + 1) else 2 * ‖X'.1‖ ^ 2
  have hP_gt : ((‖Y'.1‖ + 1) / 3) ^ 2 * (((‖Y'.1‖ + 1) / 3) ^ 2 + 1) < P_val := by
    dsimp only [P_val]
    split_ifs with h1
    · rw [← aMax_sq_mid hY_gt_half.le h1]
      have : (aMax ‖Y'.1‖) ^ 2 < ‖X'.1‖ ^ 2 := by nlinarith only [hgt, aMax_pos (norm_nonneg Y'.1)]
      have hfac : 0 < ‖Y'.1‖ ^ 2 * (‖Y'.1‖ ^ 2 + 1) := mul_pos (sq_pos_of_pos hY_pos) (by positivity)
      nlinarith only [this, hfac]
    · push Not at h1
      rw [← aMax_sq_hi h1.le]
      nlinarith only [hgt, aMax_pos (norm_nonneg Y'.1)]
  have hP_le2 : P_val ≤ 2 := by
    dsimp only [P_val]; split_ifs with h1
    · have hX2 : ‖X'.1‖ ^ 2 ≤ 1 := by nlinarith only [hX_le1, hX_pos]
      have hY2 : ‖Y'.1‖ ^ 2 ≤ 1 := by nlinarith only [h1, hY_pos]
      have hXY : ‖X'.1‖ ^ 2 * ‖Y'.1‖ ^ 2 ≤ 1 := by nlinarith only [hX2, hY2, sq_nonneg ‖X'.1‖, sq_nonneg ‖Y'.1‖]
      have hXY_nn : 0 ≤ ‖X'.1‖ ^ 2 * ‖Y'.1‖ ^ 2 := by positivity
      nlinarith only [hXY, hXY_nn, hY2]
    · nlinarith only [hX_le1, hX_pos]
  let r2 : ℝ := (-1 + Real.sqrt (1 + 4 * P_val)) / 2
  have hP_pos : 0 < P_val := lt_trans (by positivity) hP_gt
  have hr2_quad : r2 * (r2 + 1) = P_val := by
    dsimp only [r2]
    have hsq : Real.sqrt (1 + 4 * P_val) ^ 2 = 1 + 4 * P_val := Real.sq_sqrt (by linarith)
    nlinarith
  have hr2_gt : ((‖Y'.1‖ + 1) / 3) ^ 2 < r2 := by
    by_contra hle; push Not at hle
    have hr2_nn : 0 ≤ r2 := by
      dsimp only [r2]; have : (1 : ℝ) ≤ Real.sqrt (1 + 4 * P_val) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      linarith
    nlinarith [sq_nonneg ((‖Y'.1‖ + 1) / 3)]
  have hr2_le1 : r2 ≤ 1 := by
    by_contra hgt1; push Not at hgt1; nlinarith
  let r : ℝ := Real.sqrt r2
  have hr_sq : r ^ 2 = r2 := Real.sq_sqrt (by linarith [sq_nonneg ((‖Y'.1‖ + 1) / 3)])
  have hr_gt : (‖Y'.1‖ + 1) / 3 < r := by
    have : ((‖Y'.1‖ + 1) / 3) ^ 2 < r ^ 2 := by rwa [hr_sq]
    nlinarith [Real.sqrt_nonneg r2]
  have hr_le1 : r ≤ 1 := by nlinarith [Real.sqrt_nonneg r2, hr_sq]
  have hr_half : 1 / 2 < r := by linarith
  have hr_prod : r ^ 2 * (r ^ 2 + 1) = P_val := by rw [hr_sq]; exact hr2_quad
  -- Construct the attaching point `q_r : ModelA2` for `(α, r • θ)`!
  let qH : ModelH2 := (modelH2ToDiskCap one_pos).symm
    (⟨α.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp α.2).le⟩,
     ⟨r • θ.1, by unfold unitDisk; rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp θ.2, mul_one]; exact hr_le1⟩)
  have hqH_A : qH.1 ∈ ModelA2 := (modelH2ToDiskCap_mem_ModelA2 one_pos qH).mp (by
    dsimp only [qH]; rw [(modelH2ToDiskCap one_pos).apply_symm_apply]; exact α.2)
  let q_r : ModelA2 := ⟨qH.1, hqH_A⟩
  let x_a : {x : X // F x = a} := T.attach2Map p q_r
  -- Show `w` lies on the `O.Φ_ext` flowline from `x_a` at height `F w ≤ F (h2MapX b D O p ⟨q_r.1, q_r.2.1⟩)`!
  obtain ⟨Nx, hNx⟩ := hslab_unbdd x_a.1
  let N : ℕ := max Nx (D.slabOf p)
  have hNx' : r_sm x_a.1 < slabCut (2 * N + 2) := lt_of_lt_of_le hNx (hslab_mono.monotone (by omega))
  have hout := outer_attach_flowline_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
    O p α θ hr_half.le hr_le1 (N := N) (by omega)
  have hraw_eq : rawAttachPt D p q_r =
      (D.φ p).symm (prodEucIso 2 3 (Real.sqrt (D.ε p * (r ^ 2 + 1)) • α.1, Real.sqrt (D.ε p) • (r • θ.1))) := by
    unfold rawAttachPt stdHandle23HomeoModelH2Cap
    simp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm]
    have hsub : (⟨q_r.1, q_r.2.1⟩ : ModelH2) = qH := Subtype.ext rfl
    rw [hsub]; dsimp only [qH]; rw [(modelH2ToDiskCap one_pos).apply_symm_apply]
    have hnr : ‖r • θ.1‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp θ.2, mul_one]
    apply congrArg (fun z => (D.φ p).symm (prodEucIso 2 3 z))
    change (Real.sqrt (D.ε p * (‖r • θ.1‖ ^ 2 + 1)) • α.1, Real.sqrt (D.ε p) • (r • θ.1)) = _
    rw [hnr]
  have hdn := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q_r
    (hraw_eq.symm ▸ hout.2.2.1)
  have hFzA := F_rawAttachPt D p q_r
  have hx_eq_N : x_a.1 = O.Φ_N N (a - (v - D.ε p)) (rawAttachPt D p q_r) := by
    dsimp only [x_a]; rw [T.attach2Map_val p q_r]
    have hε1 : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
    have hε2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
    exact O.Φ_ext_eq_N N (rawAttachPt D p q_r) (a - (v - D.ε p)) (hraw_eq.symm ▸ hout.2.2.1)
      (by rw [hFzA]; linarith [D.ε_pos p]) (by rw [hFzA]; linarith [D.ε_pos p])
      (by rw [hFzA]; linarith) (by rw [hFzA]; linarith)
      (fun s hs => by rw [Set.uIcc_of_ge hdn.1] at hs; exact fun h => hdn.2.1 s hs (obsSet_subset_clObsSet D h))
      _ Set.right_mem_uIcc
  -- Verify `w = O.Φ_N N (F w - a) x_a.1` AND `F w < hSeam x_a`!
  have hw_on_flow : O.Φ_N N (F w - a) x_a.1 = w ∧ F w ≤ F (h2MapX b D O p ⟨q_r.1, q_r.2.1⟩) := by
    have hX'_eq : X'.1 = ‖X'.1‖ • α.1 := by dsimp only [α]; rw [smul_smul, mul_one_div_cancel hX_pos.ne', one_smul]
    have hY'_eq : Y'.1 = ‖Y'.1‖ • θ.1 := by dsimp only [θ]; rw [smul_smul, mul_one_div_cancel hY_pos.ne', one_smul]
    have hF_flow : O.Φ_N N (F w - a) x_a.1 = w := by
      rw [hx_eq_N, O.ΦN_add, show F w - a + (a - (v - D.ε p)) = F w - (v - D.ε p) by ring, hraw_eq]
      by_cases hY1 : ‖Y'.1‖ ≤ 1
      · have hP_eq : P_val = ‖X'.1‖ ^ 2 * ‖Y'.1‖ ^ 2 * (‖Y'.1‖ ^ 2 + 1) := by dsimp only [P_val]; rw [ite_eq_left hY1]
        have hr_le_Y : r ≤ ‖Y'.1‖ := by
          have hprod_le : r ^ 2 * (r ^ 2 + 1) ≤ ‖Y'.1‖ ^ 2 * (‖Y'.1‖ ^ 2 + 1) := by
            rw [hr_prod, hP_eq]
            have hX2 : ‖X'.1‖ ^ 2 ≤ 1 := by nlinarith only [hX_le1, hX_pos]
            have hfac : 0 ≤ ‖Y'.1‖ ^ 2 * (‖Y'.1‖ ^ 2 + 1) := by positivity
            nlinarith only [hX2, hfac]
          by_contra hgt'; push Not at hgt'
          have hsq_gt : ‖Y'.1‖ ^ 2 < r ^ 2 := by nlinarith only [hgt', hY_pos]
          nlinarith only [hprod_le, hsq_gt, sq_nonneg ‖Y'.1‖, sq_nonneg r]
        have hac_eq : (r / ‖Y'.1‖) * Real.sqrt ((r ^ 2 + 1) / (‖Y'.1‖ ^ 2 + 1)) = ‖X'.1‖ := by
          have hsq : ((r / ‖Y'.1‖) * Real.sqrt ((r ^ 2 + 1) / (‖Y'.1‖ ^ 2 + 1))) ^ 2 = ‖X'.1‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            field_simp [hY_pos.ne', (show ‖Y'.1‖ ^ 2 + 1 ≠ 0 by positivity)]
            rw [hr_prod, hP_eq]; ring
          have hnn : 0 ≤ (r / ‖Y'.1‖) * Real.sqrt ((r ^ 2 + 1) / (‖Y'.1‖ ^ 2 + 1)) :=
            mul_nonneg (div_nonneg (by linarith : (0 : ℝ) ≤ r) hY_pos.le) (Real.sqrt_nonneg _)
          nlinarith only [hsq, hX_pos, hnn]
        have hev := hout.2.2.2.2.2.1 ‖Y'.1‖ hr_le_Y hY1
        dsimp only at hev
        have hzc_eq : (D.φ p).symm (prodEucIso 2 3
            (Real.sqrt (D.ε p * (‖Y'.1‖ ^ 2 + 1)) •
              (((r / ‖Y'.1‖) * Real.sqrt ((r ^ 2 + 1) / (‖Y'.1‖ ^ 2 + 1))) • α.1),
             Real.sqrt (D.ε p) • (‖Y'.1‖ • θ.1))) = w := by
          rw [hac_eq, ← hX'_eq, ← hY'_eq, ← hw_ch, chimneyPoint_of_le_one D O p X' Y' hY1]; rfl
        rw [hzc_eq] at hev; exact hev.2.2
      · push Not at hY1
        have hP_eq : P_val = 2 * ‖X'.1‖ ^ 2 := by dsimp only [P_val]; rw [ite_eq_right (not_le.mpr hY1)]
        have hhr_nn : (0 : ℝ) ≤ r := by linarith
        have hrho_eq : rhoBelt r = ‖X'.1‖ := by
          have h1 := two_mul_rhoBelt_sq r; rw [hr_prod, hP_eq] at h1
          nlinarith only [h1, rhoBelt_nonneg hhr_nn, hX_pos]
        have hs_w := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
          O p X' Y' hY1.le (N := N) (by omega)
        let wTop : Metric.closedBall (0 : Euc 2) 2 :=
          ⟨rhoBelt r • α.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (rhoBelt_nonneg hhr_nn),
              mem_sphere_zero_iff_norm.mp α.2, mul_one]; linarith [rhoBelt_le_one hhr_nn hr_le1]⟩
        have hw_m : (⟨X'.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X'.2])⟩ : Metric.closedBall (0 : Euc 2) 2) = wTop := by
          apply Subtype.ext; change X'.1 = rhoBelt r • α.1; rw [hrho_eq]; exact hX'_eq
        have hθ_m : (⟨(1 / ‖Y'.1‖) • Y'.1, by
            rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos one_pos hY_pos), one_div, inv_mul_cancel₀ hY_pos.ne']⟩ : unitSphere 3) = θ := rfl
        have hw_eq_Φ : w = O.Φ_N N ((‖Y'.1‖ - 1) * (b - F (rawTubePt D p wTop θ))) (rawTubePt D p wTop θ) := by
          have h1 := hs_w.1; rw [hw_ch, hw_m, hθ_m] at h1; exact h1
        have hFw_eq : F w = F (rawTubePt D p wTop θ) + (‖Y'.1‖ - 1) * (b - F (rawTubePt D p wTop θ)) := by
          have h1 := hs_w.2.1; rw [hw_ch, hw_m, hθ_m] at h1; exact h1
        calc O.Φ_N N (F w - (v - D.ε p))
              ((D.φ p).symm (prodEucIso 2 3 (Real.sqrt (D.ε p * (r ^ 2 + 1)) • α.1, Real.sqrt (D.ε p) • (r • θ.1))))
            = O.Φ_N N (((‖Y'.1‖ - 1) * (b - F (rawTubePt D p wTop θ))) +
                (F (rawTubePt D p wTop θ) - (v - D.ε p)))
                ((D.φ p).symm (prodEucIso 2 3 (Real.sqrt (D.ε p * (r ^ 2 + 1)) • α.1, Real.sqrt (D.ε p) • (r • θ.1)))) := by
              rw [hFw_eq]; congr 1; ring
          _ = O.Φ_N N ((‖Y'.1‖ - 1) * (b - F (rawTubePt D p wTop θ)))
                (O.Φ_N N (F (rawTubePt D p wTop θ) - (v - D.ε p))
                  ((D.φ p).symm (prodEucIso 2 3 (Real.sqrt (D.ε p * (r ^ 2 + 1)) • α.1, Real.sqrt (D.ε p) • (r • θ.1))))) :=
              (O.ΦN_add _ _ _ _).symm
          _ = w := by rw [hout.2.2.2.2.1, ← hw_eq_Φ]
    refine ⟨hF_flow, ?_⟩
    -- Show `F w ≤ F (h2MapX b D O p ⟨q_r.1, q_r.2.1⟩)` by contradiction: if `F (h2MapX b D O p ⟨q_r.1, q_r.2.1⟩) < F w`, then `z_s` is strictly below `w` on the same flowline,
    -- impossible since `‖Y'‖ < 3 * r - 1`!
    by_contra hgt_s; push Not at hgt_s
    -- Since `F (h2MapX b D O p ⟨q_r.1, q_r.2.1⟩) < F w ≤ b`, `O.Φ_N N (hSeam x_a - a) x_a.1 = (h2Map p ⟨q_r.1, q_r.2.1⟩).1`,
    -- wait: we can directly compute `hSeam x_a` from `q_r` and compare against `F w`!
        -- Note `(h2Map p ⟨q_r.1, q_r.2.1⟩).1` has `‖Y'_seam‖ = 3 * r - 1 > ‖Y'‖`, while BOTH lie on the SAME strictly-increasing-`F`
    -- trajectory `τ ↦ O.Φ_N N τ x_a.1`! Wait: check `F(z_s) > F(w)` directly via the 3 cases!
        -- Actually, even simpler! On the trajectory `τ ↦ O.Φ_N N τ x_a.1`, `F` is strictly increasing AND
    -- `‖Y'‖ < 3 * r - 1`: if `‖Y'‖ ≤ 1 < 3 * r - 1`, `w ∈ rawHandle2` has `F w ≤ F zTop < F z_s`;
    -- if `‖Y'‖ ≤ 3 * r - 1 ≤ 1`, `F` inside `rawHandle2` is strictly increasing in `c` (`ε(c² - P/c²)`);
    -- if `1 < ‖Y'‖ < 3 * r - 1`, `F` in chimney is `F zTop + (c - 1)(b - F zTop)`, strictly increasing in `c`!
    have h3r_gt : ‖Y'.1‖ < 3 * r - 1 := by linarith
    have hY'_s_norm : ‖(toChim ⟨q_r.1, q_r.2.1⟩).2.1‖ = 3 * r - 1 := by
      have hsub : (⟨q_r.1, q_r.2.1⟩ : ModelH2) = qH := Subtype.ext rfl
      change ‖radialStretch3 (modelH2ToDiskCap one_pos ⟨q_r.1, q_r.2.1⟩).2.1‖ = _
      rw [hsub]; dsimp only [qH]; rw [(modelH2ToDiskCap one_pos).apply_symm_apply, norm_radialStretch3]
      have hnr : ‖r • θ.1‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp θ.2, mul_one]
      rw [hnr]; unfold cSeam; rw [ite_eq_right (not_le.mpr hr_half)]
    have hY'_s_eq : (toChim ⟨q_r.1, q_r.2.1⟩).2.1 = (3 * r - 1) • θ.1 := by
      have hsub : (⟨q_r.1, q_r.2.1⟩ : ModelH2) = qH := Subtype.ext rfl
      change radialStretch3 (modelH2ToDiskCap one_pos ⟨q_r.1, q_r.2.1⟩).2.1 = _
      rw [hsub]; dsimp only [qH]; rw [(modelH2ToDiskCap one_pos).apply_symm_apply]
      have hnr : ‖r • θ.1‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp θ.2, mul_one]
      dsimp only; unfold radialStretch3; rw [hnr, ite_eq_right (not_le.mpr hr_half), smul_smul]
      congr 1; field_simp [(show r ≠ 0 by linarith)]
    have hX'_s_eq : (toChim ⟨q_r.1, q_r.2.1⟩).1.1 = aMax (3 * r - 1) • α.1 := by
      have hsub : (⟨q_r.1, q_r.2.1⟩ : ModelH2) = qH := Subtype.ext rfl
      change aMax ‖radialStretch3 (modelH2ToDiskCap one_pos ⟨q_r.1, q_r.2.1⟩).2.1‖ •
        (modelH2ToDiskCap one_pos ⟨q_r.1, q_r.2.1⟩).1.1 = _
      have hn := hY'_s_norm; change ‖radialStretch3 _‖ = 3 * r - 1 at hn
      rw [hn, hsub]; dsimp only [qH]; rw [(modelH2ToDiskCap one_pos).apply_symm_apply]
    -- Compute `F w` vs `F (h2Map p ⟨q_r.1, q_r.2.1⟩).1` in the 3 cases!
    have hhr_nn : (0 : ℝ) ≤ r := by linarith
    let wTop : Metric.closedBall (0 : Euc 2) 2 :=
      ⟨rhoBelt r • α.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (rhoBelt_nonneg hhr_nn),
          mem_sphere_zero_iff_norm.mp α.2, mul_one]; linarith [rhoBelt_le_one hhr_nn hr_le1]⟩
    have hFzTop : F (rawTubePt D p wTop θ) = v + D.ε p * (1 - r ^ 2 * (r ^ 2 + 1)) := by
      rw [F_rawTubePt D p wTop θ]
      have hw2 : ‖wTop.1‖ ^ 2 = rhoBelt r ^ 2 := by
        dsimp only [wTop]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rhoBelt_nonneg hhr_nn),
          mem_sphere_zero_iff_norm.mp α.2, mul_one]
      rw [hw2]; have hrb := two_mul_rhoBelt_sq r; linear_combination -D.ε p * hrb
    have hFw_calc : (‖Y'.1‖ ≤ 1 → F w = v - D.ε p * r ^ 2 * (r ^ 2 + 1) / ‖Y'.1‖ ^ 2 + D.ε p * ‖Y'.1‖ ^ 2) ∧
        (1 < ‖Y'.1‖ → F w = F (rawTubePt D p wTop θ) + (‖Y'.1‖ - 1) * (b - F (rawTubePt D p wTop θ))) := by
      constructor
      · intro hY1
        rw [← hw_ch, chimneyPoint_of_le_one D O p X' Y' hY1]
        have hmem := ((stdHandle23HomeoDisk (D.ε_pos p)).symm (X', ⟨Y'.1, mem_closedBall_zero_iff.mpr hY1⟩)).2
        have htgt : prodEucIso 2 3 ((stdHandle23HomeoDisk (D.ε_pos p)).symm (X', ⟨Y'.1, mem_closedBall_zero_iff.mpr hY1⟩)).1 ∈ (D.φ p).target := by
          have hsq := stdHandle23_norm_sq_le (D.ε_pos p) hmem
          exact D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; nlinarith only [hsq, D.ε_le_R p, D.R_pos p, D.ε_pos p, norm_nonneg (prodEucIso 2 3 ((stdHandle23HomeoDisk (D.ε_pos p)).symm (X', ⟨Y'.1, mem_closedBall_zero_iff.mpr hY1⟩)).1)]))
        rw [D.φ_quad p _ htgt, morseQuad_prodEucIso_23]; unfold morseModel
        have hn1 : ‖Real.sqrt (D.ε p * (‖Y'.1‖ ^ 2 + 1)) • X'.1‖ ^ 2 = D.ε p * (‖Y'.1‖ ^ 2 + 1) * ‖X'.1‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
        have hn2 : ‖Real.sqrt (D.ε p) • Y'.1‖ ^ 2 = D.ε p * ‖Y'.1‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (D.ε_pos p).le]
        change v + (-‖Real.sqrt (D.ε p * (‖Y'.1‖ ^ 2 + 1)) • X'.1‖ ^ 2 + ‖Real.sqrt (D.ε p) • Y'.1‖ ^ 2) = _
        rw [hn1, hn2]
        have hP_eq : r ^ 2 * (r ^ 2 + 1) = ‖X'.1‖ ^ 2 * ‖Y'.1‖ ^ 2 * (‖Y'.1‖ ^ 2 + 1) := by
          rw [hr_prod]; dsimp only [P_val]; rw [ite_eq_left hY1]
        have hP' : D.ε p * r ^ 2 * (r ^ 2 + 1) = D.ε p * (‖X'.1‖ ^ 2 * ‖Y'.1‖ ^ 2 * (‖Y'.1‖ ^ 2 + 1)) := by
          rw [mul_assoc, hP_eq]
        rw [hP']; field_simp [hY_pos.ne']; ring
      · intro hY1
        have hs_w := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
          O p X' Y' hY1.le (N := N) (by omega)
        have hP_eq : P_val = 2 * ‖X'.1‖ ^ 2 := by dsimp only [P_val]; rw [ite_eq_right (not_le.mpr hY1)]
        have hrho_eq : rhoBelt r = ‖X'.1‖ := by
          have h1 := two_mul_rhoBelt_sq r; rw [hr_prod, hP_eq] at h1
          nlinarith only [h1, rhoBelt_nonneg hhr_nn, hX_pos]
        have hw_m : (⟨X'.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X'.2])⟩ : Metric.closedBall (0 : Euc 2) 2) = wTop := by
          apply Subtype.ext; change X'.1 = rhoBelt r • α.1; rw [hrho_eq]; exact hX'_eq
        have hθ_m : (⟨(1 / ‖Y'.1‖) • Y'.1, by
            rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos one_pos hY_pos), one_div, inv_mul_cancel₀ hY_pos.ne']⟩ : unitSphere 3) = θ := rfl
        have h1 := hs_w.2.1; rw [hw_ch, hw_m, hθ_m] at h1; exact h1
    have hFs_calc : (3 * r - 1 ≤ 1 → F (h2MapX b D O p ⟨q_r.1, q_r.2.1⟩) = v - D.ε p * r ^ 2 * (r ^ 2 + 1) / (3 * r - 1) ^ 2 + D.ε p * (3 * r - 1) ^ 2) ∧
        (1 < 3 * r - 1 → F (h2MapX b D O p ⟨q_r.1, q_r.2.1⟩) = F (rawTubePt D p wTop θ) + (3 * r - 2) * (b - F (rawTubePt D p wTop θ))) := by
      constructor
      · intro h31
        change F (chimneyPoint b D O p (toChim ⟨q_r.1, q_r.2.1⟩).1 (toChim ⟨q_r.1, q_r.2.1⟩).2) = _
        rw [chimneyPoint_of_le_one D O p _ _ (by rw [hY'_s_norm]; exact h31)]
        have hmem := ((stdHandle23HomeoDisk (D.ε_pos p)).symm ((toChim ⟨q_r.1, q_r.2.1⟩).1, ⟨(toChim ⟨q_r.1, q_r.2.1⟩).2.1, mem_closedBall_zero_iff.mpr (by rw [hY'_s_norm]; exact h31)⟩)).2
        have htgt : prodEucIso 2 3 ((stdHandle23HomeoDisk (D.ε_pos p)).symm ((toChim ⟨q_r.1, q_r.2.1⟩).1, ⟨(toChim ⟨q_r.1, q_r.2.1⟩).2.1, mem_closedBall_zero_iff.mpr (by rw [hY'_s_norm]; exact h31)⟩)).1 ∈ (D.φ p).target := by
          have hsq := stdHandle23_norm_sq_le (D.ε_pos p) hmem
          exact D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; nlinarith only [hsq, D.ε_le_R p, D.R_pos p, D.ε_pos p, norm_nonneg (prodEucIso 2 3 ((stdHandle23HomeoDisk (D.ε_pos p)).symm ((toChim ⟨q_r.1, q_r.2.1⟩).1, ⟨(toChim ⟨q_r.1, q_r.2.1⟩).2.1, mem_closedBall_zero_iff.mpr (by rw [hY'_s_norm]; exact h31)⟩)).1)]))
        rw [D.φ_quad p _ htgt, morseQuad_prodEucIso_23]; unfold morseModel
        change v + (-‖Real.sqrt (D.ε p * (‖(toChim ⟨q_r.1, q_r.2.1⟩).2.1‖ ^ 2 + 1)) • (toChim ⟨q_r.1, q_r.2.1⟩).1.1‖ ^ 2 +
          ‖Real.sqrt (D.ε p) • (toChim ⟨q_r.1, q_r.2.1⟩).2.1‖ ^ 2) = _
        have hn1 : ‖Real.sqrt (D.ε p * (‖(toChim ⟨q_r.1, q_r.2.1⟩).2.1‖ ^ 2 + 1)) • (toChim ⟨q_r.1, q_r.2.1⟩).1.1‖ ^ 2 =
            D.ε p * ((3 * r - 1) ^ 2 + 1) * aMax (3 * r - 1) ^ 2 := by
          rw [hY'_s_norm, hX'_s_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (aMax_pos (by linarith)),
            mem_sphere_zero_iff_norm.mp α.2, mul_one, mul_pow, Real.sq_sqrt (by positivity)]
        have hn2 : ‖Real.sqrt (D.ε p) • (toChim ⟨q_r.1, q_r.2.1⟩).2.1‖ ^ 2 = D.ε p * (3 * r - 1) ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (D.ε_pos p).le, hY'_s_norm]
        rw [hn1, hn2]
        have ha2 := aMax_sq_mid (by linarith : (1 / 2 : ℝ) ≤ 3 * r - 1) h31
        rw [show (3 * r - 1 + 1) / 3 = r by ring] at ha2
        field_simp [(show 3 * r - 1 ≠ 0 by linarith)]
        linear_combination -D.ε p * ha2
      · intro h31
        change F (chimneyPoint b D O p (toChim ⟨q_r.1, q_r.2.1⟩).1 (toChim ⟨q_r.1, q_r.2.1⟩).2) = _
        have hs_s := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
          O p (toChim ⟨q_r.1, q_r.2.1⟩).1 (toChim ⟨q_r.1, q_r.2.1⟩).2 (by rw [hY'_s_norm]; exact h31.le) (N := N) (by omega)
        have hw_m : (⟨(toChim ⟨q_r.1, q_r.2.1⟩).1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (toChim ⟨q_r.1, q_r.2.1⟩).1.2])⟩ : Metric.closedBall (0 : Euc 2) 2) = wTop := by
          apply Subtype.ext; change (toChim ⟨q_r.1, q_r.2.1⟩).1.1 = rhoBelt r • α.1
          rw [hX'_s_eq, ← rhoBelt_eq_aMax (by linarith)]
        have hθ_m : (⟨(1 / ‖(toChim ⟨q_r.1, q_r.2.1⟩).2.1‖) • (toChim ⟨q_r.1, q_r.2.1⟩).2.1, by
            rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos one_pos (by rw [hY'_s_norm]; linarith)), one_div, inv_mul_cancel₀ (by rw [hY'_s_norm]; linarith)]⟩ : unitSphere 3) = θ := by
          apply Subtype.ext
          change (1 / ‖(toChim ⟨q_r.1, q_r.2.1⟩).2.1‖) • (toChim ⟨q_r.1, q_r.2.1⟩).2.1 = θ.1
          rw [hY'_s_norm, hY'_s_eq, smul_smul, one_div_mul_cancel (by linarith), one_smul]
        have h1 := hs_s.2.1; rw [hw_m, hθ_m] at h1
        change F (chimneyPoint b D O p (toChim ⟨q_r.1, q_r.2.1⟩).1 (toChim ⟨q_r.1, q_r.2.1⟩).2) =
          F (rawTubePt D p wTop θ) + (‖(toChim ⟨q_r.1, q_r.2.1⟩).2.1‖ - 1) * (b - F (rawTubePt D p wTop θ)) at h1
        rw [hY'_s_norm] at h1; linarith
    by_cases hY1 : ‖Y'.1‖ ≤ 1
    · by_cases h31 : 3 * r - 1 ≤ 1
      · rw [hFw_calc.1 hY1, hFs_calc.1 h31] at hgt_s
        have hinv : D.ε p * r ^ 2 * (r ^ 2 + 1) / (3 * r - 1) ^ 2 ≤ D.ε p * r ^ 2 * (r ^ 2 + 1) / ‖Y'.1‖ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [h3r_gt, hY_pos])
        have hsq_lt : ‖Y'.1‖ ^ 2 < (3 * r - 1) ^ 2 := by nlinarith only [h3r_gt, hY_pos]
        nlinarith only [hgt_s, hinv, hsq_lt, D.ε_pos p]
      · push Not at h31
        rw [hFw_calc.1 hY1, hFs_calc.2 h31] at hgt_s
        have hYsq : ‖Y'.1‖ ^ 2 ≤ 1 := by nlinarith only [hY1, hY_pos]
        have hinv : D.ε p * r ^ 2 * (r ^ 2 + 1) ≤ D.ε p * r ^ 2 * (r ^ 2 + 1) / ‖Y'.1‖ ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have hPnn : 0 ≤ D.ε p * r ^ 2 * (r ^ 2 + 1) := by positivity
          nlinarith only [hYsq, hPnn]
        have hFzTop_le : F (rawTubePt D p wTop θ) ≤ b := (F_rawTubePt_mem_Icc D p wTop θ).2
        nlinarith only [hgt_s, hFzTop, hFzTop_le, hinv, hYsq, h31, D.ε_pos p]
    · push Not at hY1
      have h31 : 1 < 3 * r - 1 := by linarith
      rw [hFw_calc.2 hY1, hFs_calc.2 h31] at hgt_s
      have hFzTop_le : F (rawTubePt D p wTop θ) ≤ b := (F_rawTubePt_mem_Icc D p wTop θ).2
      nlinarith only [hgt_s, hFzTop_le, h3r_gt]
  exact ⟨q_r, N, hNx', hw_on_flow.1, hw_on_flow.2⟩

set_option maxHeartbeats 400000 in
private lemma cover_lo_exterior_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D)
    {w : X} (hwa : a ≤ F w) (hwb : F w ≤ b)
    (hCh : ¬ ∃ p, ∃ X' Y', chimneyPoint b D O p X' Y' = w) :
    ∃ (M : ℕ) (x_a : {x : X // F x = a}),
      r_sm w < slabCut (2 * M + 2) ∧
      r_sm x_a.1 < slabCut (2 * (M + 1) + 2) ∧
      (∀ τ ∈ Set.Icc (a - F w) 0, O.Φ_N M τ w ∉ ⋃ p, rawHandle2 D p) ∧
      (∀ s ∈ Set.uIcc 0 (a - F w), O.Φ_N M s w ∉ obsSet D) ∧
      x_a.1 = O.Φ_N M (a - F w) w := by
  obtain ⟨M, hM⟩ := hslab_unbdd w
  have hUnion_raw_cl : IsClosed (⋃ p : CritInStrip5D F a b, rawHandle2 D p) := by
    have hlf : LocallyFinite (fun p : CritInStrip5D F a b => rawHandle2 D p) :=
      (locallyFinite_BR hr_cont hslab_mono hslab_unbdd hδ_pos D).subset fun p => fun z hz => by
        rcases rawHandle2_sub_halfBall D p hz with ⟨u, hu, hu_eq⟩
        exact ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), hu_eq⟩
    exact hlf.isClosed_iUnion fun p => by
      have hcomp : IsCompact (rawHandle2 D p) := by
        have hEq : rawHandle2 D p = (fun q : unitDisk 2 × unitDisk 3 =>
            (D.φ p).symm (prodEucIso 2 3 ((stdHandle23HomeoDisk (D.ε_pos p)).symm q).1)) '' Set.univ := by
          ext z; constructor
          · rintro ⟨_, ⟨pt, hpt, rfl⟩, rfl⟩
            refine ⟨stdHandle23HomeoDisk (D.ε_pos p) ⟨pt, hpt⟩, Set.mem_univ _, ?_⟩
            dsimp only
            rw [(stdHandle23HomeoDisk (D.ε_pos p)).symm_apply_apply]
          · rintro ⟨q, _, rfl⟩
            exact ⟨_, ⟨_, ((stdHandle23HomeoDisk (D.ε_pos p)).symm q).2, rfl⟩, rfl⟩
        rw [hEq]
        have hcont : Continuous (fun q : unitDisk 2 × unitDisk 3 =>
            (D.φ p).symm (prodEucIso 2 3 ((stdHandle23HomeoDisk (D.ε_pos p)).symm q).1)) :=
          (D.φ p).continuousOn_symm.comp_continuous
            ((prodEucIso 2 3).continuous.comp
              (continuous_subtype_val.comp (stdHandle23HomeoDisk (D.ε_pos p)).symm.continuous))
            (fun q => D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by
              rw [dist_zero_right]
              have hsq := stdHandle23_norm_sq_le (D.ε_pos p) ((stdHandle23HomeoDisk (D.ε_pos p)).symm q).2
              nlinarith only [hsq, D.ε_le_R p, D.R_pos p, D.ε_pos p,
                norm_nonneg (prodEucIso 2 3 ((stdHandle23HomeoDisk (D.ε_pos p)).symm q).1)])))
        have : CompactSpace (unitDisk 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
        have : CompactSpace (unitDisk 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) 1)
        exact isCompact_univ.image hcont
      exact hcomp.isClosed
  have hno_raw : ∀ τ ∈ Set.Icc (a - F w) 0, O.Φ_N M τ w ∉ ⋃ p, rawHandle2 D p := by
    by_contra hhit; push Not at hhit
    let Hit : Set ℝ := {τ ∈ Set.Icc (a - F w) 0 | O.Φ_N M τ w ∈ ⋃ p, rawHandle2 D p}
    have hHit_ne : Hit.Nonempty := by rcases hhit with ⟨τ, hτ, hm⟩; exact ⟨τ, hτ, hm⟩
    have hγ_cont : Continuous (fun τ => O.Φ_N M τ w) :=
      (O.ΦN_sm M).continuous.comp (continuous_id.prodMk continuous_const)
    have hHit_cl : IsClosed Hit := isClosed_Icc.inter (hUnion_raw_cl.preimage hγ_cont)
    let τ₂ : ℝ := sSup Hit
    have hτ₂_mem : τ₂ ∈ Hit := hHit_cl.csSup_mem hHit_ne ⟨0, fun _ h => h.1.2⟩
    have hτ₂_neg : τ₂ < 0 := lt_of_le_of_ne hτ₂_mem.1.2 fun h0 => by
      rcases Set.mem_iUnion.mp hτ₂_mem.2 with ⟨p, _, ⟨pt, hpt, rfl⟩, hpt_eq⟩
      rw [h0, O.ΦN_zero] at hpt_eq
      let d := stdHandle23HomeoDisk (D.ε_pos p) ⟨pt, hpt⟩
      let Y_d : Metric.closedBall (0 : Euc 3) 2 :=
        ⟨d.2.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp d.2.2])⟩
      refine hCh ⟨p, d.1, Y_d, ?_⟩
      rw [chimneyPoint_of_le_one D O p d.1 Y_d (mem_closedBall_zero_iff.mp d.2.2)]
      have hd_eq : (d.1, (⟨Y_d.1, mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp d.2.2)⟩ : unitDisk 3)) = d := rfl
      rw [hd_eq, (stdHandle23HomeoDisk (D.ε_pos p)).symm_apply_apply]; exact hpt_eq
    obtain ⟨p, hp_raw⟩ := Set.mem_iUnion.mp hτ₂_mem.2
    have hno_after : ∀ s ∈ Set.Ioc τ₂ 0, O.Φ_N M s w ∉ ⋃ q, rawHandle2 D q := fun s hs hmem => by
      have hle := le_csSup ⟨0, fun _ h => (by exact h.1.2)⟩ (show s ∈ Hit from ⟨⟨hτ₂_mem.1.1.trans hs.1.le, hs.2⟩, hmem⟩)
      linarith [hs.1]
    -- Note `z₂ := O.Φ_N M τ₂ w` cannot be in `clObsSet D` (since `clObsSet D` is strictly inside the interior of `rawHandle2 D p`)!
    set z₂ := O.Φ_N M τ₂ w
    rcases hp_raw with ⟨_, ⟨pt₂, hpt₂, rfl⟩, hpt₂_eq⟩
    have hpt₂_b : prodEucIso 2 3 pt₂ ∈ Metric.ball (0 : Euc5) (D.R p / 2) := by
      have h1 := stdHandle23_norm_sq_le (D.ε_pos p) hpt₂
      rw [Metric.mem_ball, dist_zero_right]; nlinarith only [h1, D.ε_le_R p, D.R_pos p, D.ε_pos p, norm_nonneg (prodEucIso 2 3 pt₂)]
    have hpt₂_tgt : prodEucIso 2 3 pt₂ ∈ (D.φ p).target :=
      D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hpt₂_b))
    -- Show `‖pt₂.2‖² = D.ε p`! (Otherwise `‖pt₂.2‖² < ε`, and for small `s > 0`, `F` increases so `morseModel > -ε` and `‖v'‖² < ε`, putting `O.Φ_N M (τ₂ + s) w ∈ rawHandle2 D p`, contradicting `hno_after`!)
    have hv₂_eq : ‖pt₂.2‖ ^ 2 = D.ε p := by
      by_contra hne
      have hv₂_lt : ‖pt₂.2‖ ^ 2 < D.ε p := lt_of_le_of_ne hpt₂.2 hne
      -- Wait: if `pt₂` is in `clObsSet D`, it is ALSO in the open interior of `rawHandle2 D p` (`‖y‖² < ε/2`),
      -- and in fact ANY point of `rawHandle2 D p` with `‖pt₂.2‖² < ε` and `morseModel > -ε` is in the interior of `rawHandle2 D p`;
      -- if `morseModel = -ε` and `‖pt₂.2‖² < ε`, then `‖pt₂.1‖² ≥ ε > ε/4`, so `z₂ ∉ clObsSet D`, hence `F` strictly increases at `τ₂`!
      have hopen_int : ∀ z', z' ∈ (D.φ p).source → D.φ p z' ∈ Metric.ball (0 : Euc5) (D.R p / 2) →
          ‖((prodEucIso 2 3).symm (D.φ p z')).2‖ ^ 2 < D.ε p →
          v - D.ε p ≤ F z' → z' ∈ rawHandle2 D p := fun z' hz's hz'b hz'v hz'F => by
        have hz't : D.φ p z' ∈ (D.φ p).target :=
          D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hz'b))
        have hqF := D.φ_quad p (D.φ p z') hz't
        rw [(D.φ p).left_inv hz's] at hqF
        have hmod : -D.ε p ≤ morseModel 2 3 ((prodEucIso 2 3).symm (D.φ p z')) := by
          have := morseQuad_prodEucIso_23 ((prodEucIso 2 3).symm (D.φ p z'))
          rw [(prodEucIso 2 3).apply_symm_apply] at this; linarith
        refine ⟨D.φ p z', ⟨(prodEucIso 2 3).symm (D.φ p z'), ⟨hmod, hz'v.le⟩, (prodEucIso 2 3).apply_symm_apply _⟩,
          (D.φ p).left_inv hz's⟩
      -- `O_small` is an open neighborhood of `z₂` in `X` where `z' ∈ (D.φ p).source`, `D.φ p z' ∈ ball 0 (R/2)`, and `‖v'‖² < ε`!
      let O_euc : Set Euc5 := Metric.ball (0 : Euc5) (D.R p / 2) ∩
        {y : Euc5 | ‖((prodEucIso 2 3).symm y).2‖ ^ 2 < D.ε p}
      let O_small : Set X := (D.φ p).source ∩ (D.φ p) ⁻¹' O_euc
      have hOs_open : IsOpen O_small := (D.φ p).continuousOn.isOpen_inter_preimage (D.φ p).open_source
        (Metric.isOpen_ball.inter (isOpen_lt ((continuous_norm.comp (continuous_snd.comp (prodEucIso 2 3).symm.continuous)).pow 2) continuous_const))
      have hz₂_Os : z₂ ∈ O_small := by
        refine ⟨hpt₂_eq ▸ (D.φ p).map_target hpt₂_tgt, ?_⟩
        change D.φ p z₂ ∈ O_euc; rw [← hpt₂_eq, (D.φ p).right_inv hpt₂_tgt]
        exact ⟨hpt₂_b, by change ‖((prodEucIso 2 3).symm (prodEucIso 2 3 pt₂)).2‖ ^ 2 < D.ε p; rw [(prodEucIso 2 3).symm_apply_apply]; exact hv₂_lt⟩
      obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp (hOs_open.preimage hγ_cont) τ₂ hz₂_Os
      -- Pick `s ∈ (τ₂, min 0 (τ₂ + δ₁))`:
      let s : ℝ := (τ₂ + min 0 (τ₂ + δ₁)) / 2
      have hs_gt : τ₂ < s := by dsimp only [s]; linarith [lt_min hτ₂_neg (show τ₂ < τ₂ + δ₁ by linarith)]
      have hs_le0 : s ≤ 0 := by dsimp only [s]; linarith [min_le_left 0 (τ₂ + δ₁)]
      have hs_Os : O.Φ_N M s w ∈ O_small := hδ₁_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; dsimp only [s]
        linarith [min_le_right 0 (τ₂ + δ₁)])
      -- Check `v - D.ε p ≤ F (O.Φ_N M s w)`!
      -- Note `∀ r ∈ (τ₂, 0], O.Φ_N M r w ∉ obsSet D` (since `obsSet D ⊆ ⋃ q, rawHandle2 D q`!),
      -- so by backward `O.trap_N` on `[s, 0]` (avoiding `obsSet D`), `F (O.Φ_N M r w) = F w + r` on `[s, 0]`,
      -- and by continuity at `τ₂`, `F (O.Φ_N M τ₂ w) = F w + τ₂`, so `F (O.Φ_N M s w) = F z₂ + (s - τ₂) > F z₂ ≥ v - ε`!
      have hF_after : ∀ r ∈ Set.Ioc τ₂ 0, F (O.Φ_N M r w) = F w + r := fun r hr => by
        have htr := O.trap_N M w r hM hwa hwb
          (by linarith [hτ₂_mem.1.1, hr.1]) (by linarith [hr.2, hwb])
          (fun r' hr' => by rw [Set.uIcc_of_ge hr.2] at hr'; exact fun h => hno_after r' ⟨lt_of_lt_of_le hr.1 hr'.1, hr'.2⟩ (obsSet_subset_iUnion_rawHandle2 D h))
          r Set.right_mem_uIcc
        exact htr.2.1
      have hF_z2 : F z₂ = F w + τ₂ := by
        -- Limit of `F (O.Φ_N M r w) = F w + r` as `r → τ₂⁺`!
        have hlim1 : Tendsto (fun r => F (O.Φ_N M r w)) (𝓝[>] τ₂) (𝓝 (F z₂)) :=
          (hF_sm.continuous.comp hγ_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto (fun r => F w + r) (𝓝[>] τ₂) (𝓝 (F w + τ₂)) :=
          (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hev : (fun r => F (O.Φ_N M r w)) =ᶠ[𝓝[>] τ₂] fun r => F w + r := by
          filter_upwards [Ioo_mem_nhdsGT hτ₂_neg] with r hr; exact hF_after r ⟨hr.1, hr.2.le⟩
        exact tendsto_nhds_unique (hlim1.congr' hev) hlim2
      have hFs_ge : v - D.ε p ≤ F (O.Φ_N M s w) := by
        have hFz2_ge : v - D.ε p ≤ F z₂ := (rawHandle2_F_bounds D p ⟨_, ⟨pt₂, hpt₂, rfl⟩, hpt₂_eq⟩).1
        rw [hF_after s ⟨hs_gt, hs_le0⟩]; linarith
      exact hno_after s ⟨hs_gt, hs_le0⟩ (Set.mem_iUnion.mpr ⟨p, hopen_int _ hs_Os.1 hs_Os.2.1 hs_Os.2.2 hFs_ge⟩)
    -- Now `‖pt₂.2‖² = D.ε p` and `-ε ≤ -‖pt₂.1‖² + ε ⇒ ‖pt₂.1‖² ≤ 2 ε`, so `z₂ = rawTubePt D p X₂ θ₂`!
    have hu₂_le : ‖pt₂.1‖ ^ 2 ≤ 2 * D.ε p := by have h1 : -D.ε p ≤ -‖pt₂.1‖ ^ 2 + ‖pt₂.2‖ ^ 2 := hpt₂.1; linarith
    let X₂ : unitDisk 2 := ⟨(1 / Real.sqrt (2 * D.ε p)) • pt₂.1, by
      unfold unitDisk; rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (by linarith [D.ε_pos p])))]
      rw [one_div_mul_eq_div, div_le_one (Real.sqrt_pos.mpr (by linarith [D.ε_pos p]))]
      have hsq : ‖pt₂.1‖ ^ 2 ≤ Real.sqrt (2 * D.ε p) ^ 2 := by rw [Real.sq_sqrt (by linarith [D.ε_pos p])]; exact hu₂_le
      nlinarith only [hsq, norm_nonneg pt₂.1, Real.sqrt_nonneg (2 * D.ε p)]⟩
    let θ₂ : unitSphere 3 := ⟨(1 / Real.sqrt (D.ε p)) • pt₂.2, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (D.ε_pos p))), one_div_mul_eq_div,
        div_eq_one_iff_eq (Real.sqrt_pos.mpr (D.ε_pos p)).ne']
      have hsq : ‖pt₂.2‖ ^ 2 = Real.sqrt (D.ε p) ^ 2 := by rw [Real.sq_sqrt (D.ε_pos p).le]; exact hv₂_eq
      nlinarith only [hsq, norm_nonneg pt₂.2, Real.sqrt_nonneg (D.ε p)]⟩
    let w₂ : Metric.closedBall (0 : Euc 2) 2 :=
      ⟨X₂.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X₂.2])⟩
    have hz₂_tube : z₂ = rawTubePt D p w₂ θ₂ := by
      rw [← hpt₂_eq]; unfold rawTubePt; congr 1; congr 1; apply Prod.ext
      · dsimp only [w₂, X₂]; rw [smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr (by linarith [D.ε_pos p])).ne', one_smul]
      · dsimp only [θ₂]; rw [smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr (D.ε_pos p)).ne', one_smul]
    -- And `w = O.Φ_N M (-τ₂) z₂` with `0 < -τ₂ ≤ b - F z₂`, so `w = chimneyPoint b D O p X₂ Y₂`!
    have hFz₂_lt : F z₂ < b := by
      rw [hz₂_tube]; have hFz2 := F_rawTubePt D p w₂ θ₂
      have hε2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
      nlinarith only [hFz2, hε2, sq_nonneg ‖w₂.1‖, D.ε_pos p, hvb]
    have hz₂_nobs : z₂ ∉ obsSet D := by
      rw [← hpt₂_eq, mem_obsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hpt₂_b))]
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      have h1 : Real.sqrt (D.ε p / 4) ^ 2 ≤ ‖prodEucIso 2 3 pt₂‖ ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg (D.ε_pos p).le (by norm_num)), prodEucIso_norm_sq, hv₂_eq]; linarith [sq_nonneg ‖pt₂.1‖, D.ε_pos p]
      nlinarith only [h1, Real.sqrt_nonneg (D.ε p / 4), norm_nonneg (prodEucIso 2 3 pt₂)]
    have hav_τ₂ : ∀ s ∈ Set.uIcc 0 τ₂, O.Φ_N M s w ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge hτ₂_neg.le] at hs
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · exact hz₂_nobs
      · exact fun h => hno_after s ⟨hlt, hs.2⟩ (obsSet_subset_iUnion_rawHandle2 D h)
    have htr_τ₂ := O.trap_N M w τ₂ hM hwa hwb
      (by linarith [hτ₂_mem.1.1]) (by linarith [hwb]) hav_τ₂ τ₂ Set.right_mem_uIcc
    have hFz₂ : F z₂ = F w + τ₂ := htr_τ₂.2.1
    let c₂ : ℝ := 1 + (-τ₂) / (b - F z₂)
    have hc₂_gt1 : 1 < c₂ := by
      dsimp only [c₂]
      have hpos1 : 0 < -τ₂ := by linarith
      have hpos2 : 0 < b - F z₂ := by linarith
      linarith [div_pos hpos1 hpos2]
    have hc₂_le2 : c₂ ≤ 2 := by
      dsimp only [c₂]; have : (-τ₂) / (b - F z₂) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hwb])
      linarith
    let Y₂ : Metric.closedBall (0 : Euc 3) 2 := ⟨c₂ • θ₂.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        mem_sphere_zero_iff_norm.mp θ₂.2, mul_one]; exact hc₂_le2⟩
    have hnY₂ : ‖Y₂.1‖ = c₂ := by
      dsimp only [Y₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        mem_sphere_zero_iff_norm.mp θ₂.2, mul_one]
    let M' : ℕ := max M (D.slabOf p)
    have hs₂ := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
      O p X₂ Y₂ (by rw [hnY₂]; exact hc₂_gt1.le) (N := M') (by omega)
    have hagree' := O.agree_N M M' w τ₂ hM (lt_of_lt_of_le hM (hslab_mono.monotone (by omega)))
      hwa hwb (by linarith [hτ₂_mem.1.1]) (by linarith [hwb]) hav_τ₂
    refine hCh ⟨p, X₂, Y₂, ?_⟩
    have hθ_m : (⟨(1 / ‖Y₂.1‖) • Y₂.1, by
        rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos (by rw [hnY₂]; linarith)), one_div, inv_mul_cancel₀ (by rw [hnY₂]; linarith)]⟩ : unitSphere 3) = θ₂ := by
      apply Subtype.ext; dsimp only [Y₂]; rw [hnY₂, smul_smul, one_div_mul_cancel (by linarith), one_smul]
    have hw_m : (⟨X₂.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X₂.2])⟩ : Metric.closedBall (0 : Euc 2) 2) = w₂ := rfl
    have hmul : (‖Y₂.1‖ - 1) * (b - F (rawTubePt D p w₂ θ₂)) = -τ₂ := by
      rw [hnY₂, ← hz₂_tube]; dsimp only [c₂]; rw [add_sub_cancel_left, div_mul_cancel₀ _ (by linarith)]
    have h1 := hs₂.1; rw [hθ_m, hw_m, hmul, ← hz₂_tube] at h1
    rw [h1]
    dsimp only [z₂]; rw [hagree' τ₂ Set.right_mem_uIcc, O.ΦN_add, neg_add_cancel, O.ΦN_zero]
  -- Since `O.Φ_N M τ w ∉ ⋃ p, rawHandle2 D p` on `[a - F w, 0]`, it avoids `obsSet D` too!
  have hav_dn : ∀ s ∈ Set.uIcc 0 (a - F w), O.Φ_N M s w ∉ obsSet D := fun s hs => by
    rw [Set.uIcc_of_ge (by linarith [hwa])] at hs
    exact fun h => hno_raw s hs (obsSet_subset_iUnion_rawHandle2 D h)
  have htr_dn := O.trap_N M w (a - F w) hM hwa hwb
    (by linarith) (by linarith) hav_dn (a - F w) Set.right_mem_uIcc
  let x_a : {x : X // F x = a} := ⟨O.Φ_N M (a - F w) w, by rw [htr_dn.2.1]; ring⟩
  have hx_r : r_sm x_a.1 < slabCut (2 * (M + 1) + 2) :=
    lt_trans htr_dn.1 (hslab_mono (by omega))
  -- Verify `F w ≤ hSeam x_a`!
  exact ⟨M, x_a, hM, hx_r, hno_raw, hav_dn, rfl⟩

set_option maxHeartbeats 8000000 in
/-- **Main Pure 2-Handle Layer Theorem (`exists_lower2HandleLayer_of_morse2Trajectories_5d`)**:
Unconditionally constructs `Morse2LayerPackage5D` from `(D, O, T)` using the exact radial-stretch
and flared-seam handle chart on `ModelH2 = D² × D³`! -/
theorem exists_lower2HandleLayer_of_morse2Trajectories_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    (hK_cpt : ∀ k : ℕ, IsCompact {x : X | r_sm x ≤ slabCut k ∧ a ≤ F x ∧ F x ≤ b})
    {hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D)
    (T : Morse2TrajectoriesData5D hF_sm hreg_b D O) :
    Nonempty (Morse2LayerPackage5D hF_sm hreg_b D O T) := by
  classical
  have hr_cont : Continuous r_sm := hr_sm.continuous
  let W_ab := {x : X // a ≤ F x ∧ F x ≤ b}
  let M_a := {x : X // F x = a}
  let M_b := {x : X // F x = b}
  let DomA : Set M_a := (⋃ p, T.attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ
  -- Step 1: Define `h2Map p : ModelH2 → W_ab` and `H2 p = Set.range (h2Map p)`.
  -- Step 1: Define `h2Map p : ModelH2 → W_ab` and `H2 p = Set.range (h2Map p)`.
  let h2Map : CritInStrip5D F a b → ModelH2 → W_ab := fun p q =>
    ⟨h2MapX b D O p q,
      chimneyPoint_F_mem_Icc hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p _ _⟩
  have hh2Map_cont : ∀ p, Continuous (h2Map p) := fun p =>
    ((continuous_chimneyPoint hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p).comp continuous_toChim).subtype_mk _
  have hh2Map_inj : ∀ p, Function.Injective (h2Map p) := fun p q₁ q₂ hEq =>
    injective_toChim (injective_chimneyPoint hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb T p
      (congrArg Subtype.val hEq))
  have hModelH2_cpt : CompactSpace ModelH2 := by
    have : CompactSpace (unitDisk 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have : CompactSpace (unitDisk 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) 1)
    exact (modelH2ToDiskCap one_pos).symm.compactSpace
  have hh2_emb : ∀ p, Topology.IsClosedEmbedding (h2Map p) := fun p =>
    (hh2Map_cont p).isClosedEmbedding (hh2Map_inj p)
  let H2 : CritInStrip5D F a b → Set W_ab := fun p => Set.range (h2Map p)
  let h2Chart : ∀ p, H2 p ≃ₜ ModelH2 := fun p =>
    ((hh2_emb p).isEmbedding.toHomeomorph).symm
  have hh2Chart_symm : ∀ p (q : ModelH2), ((h2Chart p).symm q).1 = h2Map p q := fun _ _ => rfl
  -- Step 2: Attaching homeomorphisms `attach2 p : ModelA2 ≃ₜ A p` with `(attach2 p q).1 = T.attach2Map p q` by `rfl`!
  have hModelA2_cpt : CompactSpace ModelA2 := by
    have hcl : IsClosed {q : ModelH2 | q.1 ∈ ModelA2} := by
      have hEq : {q : ModelH2 | q.1 ∈ ModelA2} = (fun q : ModelH2 => (modelH2ToDiskCap one_pos q).1.1) ⁻¹' unitSphere 2 := by
        ext q; exact (modelH2ToDiskCap_mem_ModelA2 one_pos q).symm
      rw [hEq]
      exact Metric.isClosed_sphere.preimage (continuous_subtype_val.comp (continuous_fst.comp (modelH2ToDiskCap one_pos).continuous))
    have : CompactSpace {q : ModelH2 | q.1 ∈ ModelA2} := isCompact_iff_compactSpace.mp hcl.isCompact
    have eA : ModelA2 ≃ₜ {q : ModelH2 | q.1 ∈ ModelA2} :=
      { toFun := fun q => ⟨⟨q.1, q.2.1⟩, q.2⟩
        invFun := fun q => ⟨q.1.1, q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    exact eA.symm.compactSpace
  let A_set : CritInStrip5D F a b → Set M_a := fun p => Set.range (T.attach2Map p)
  have hA_emb : ∀ p, Topology.IsClosedEmbedding (T.attach2Map p) := fun p =>
    (T.continuous_attach2Map p).isClosedEmbedding (T.injective_attach2Map p)
  let attach2 : ∀ p, ModelA2 ≃ₜ A_set p := fun p => (hA_emb p).isEmbedding.toHomeomorph
  have hattach2_val : ∀ p (q : ModelA2), (attach2 p q).1 = T.attach2Map p q := fun _ _ => rfl
  -- Step 3: Exact flowline identity on `ModelA2` (from hoisted `seam_flow_exact_5d`)!
  have hseam_flow := seam_flow_exact_5d hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb T
  let hSeam : M_a → ℝ := fun x =>
    if hx : ∃ p, x ∈ A_set p then
      let p := hx.choose
      let q : ModelA2 := (attach2 p).symm ⟨x, hx.choose_spec⟩
      F (h2Map p ⟨q.1, q.2.1⟩).1
    else b
  have hhSeam_attach : ∀ (p : CritInStrip5D F a b) (q : ModelA2),
      hSeam (T.attach2Map p q) = F (h2Map p ⟨q.1, q.2.1⟩).1 := by
    intro p q
    have hx : ∃ p', T.attach2Map p q ∈ A_set p' := ⟨p, q, rfl⟩
    unfold hSeam; rw [dite_eq_left hx]
    have hp_eq : hx.choose = p := by
      by_contra hne
      exact Set.disjoint_left.mp (T.disjoint_attach2Map hne) hx.choose_spec ⟨q, rfl⟩
    have hq_eq : (attach2 hx.choose).symm ⟨T.attach2Map p q, hx.choose_spec⟩ = q := by
      apply (attach2 hx.choose).injective
      apply Subtype.ext
      rw [(attach2 hx.choose).apply_symm_apply]
      change T.attach2Map p q = T.attach2Map hx.choose q
      rw [hp_eq]
    dsimp only
    rw [hq_eq, hp_eq]
  have hhSeam_corner : ∀ (p : CritInStrip5D F a b) (q : ModelA2), q.1 ∈ ModelBelt2 →
      hSeam (T.attach2Map p q) = b := fun p q hB => by
    rw [hhSeam_attach p q]
    exact (h2MapX_F_eq_b_iff hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p ⟨q.1, q.2.1⟩).mpr hB
  have hhSeam_DomA : ∀ x ∈ DomA, hSeam x = b := by
    intro x hx
    by_cases hex : ∃ p, x ∈ A_set p
    · rcases hex with ⟨p, q, rfl⟩
      have hB : q.1 ∈ ModelBelt2 := by
        by_contra hnotB
        exact hx (Set.mem_iUnion.mpr ⟨p, q, hnotB, rfl⟩)
      exact hhSeam_corner p q hB
    · unfold hSeam; rw [dite_eq_right hex]
  have hhSeam_bounds : ∀ x : M_a, a < hSeam x ∧ hSeam x ≤ b := by
    intro x
    by_cases hex : ∃ p, x ∈ A_set p
    · rcases hex with ⟨p, q, rfl⟩
      rw [hhSeam_attach p q]
      exact ⟨(hseam_flow p q).1, (hseam_flow p q).2.1⟩
    · unfold hSeam; rw [dite_eq_right hex]; exact ⟨by linarith, le_rfl⟩
  have hh2_F_eq_b_iff := h2MapX_F_eq_b_iff hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O
  have hh2_belt_val := h2MapX_belt_val hF_sm T
  have hisOpen_intAttach := isOpen_intAttach_5d hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb T
  have hDomA_cl : IsClosed DomA := isClosed_compl_iff.mpr (isOpen_iUnion hisOpen_intAttach)
  have hhSeam_cont : Continuous hSeam := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨U₀, hU₀_nhds, hU₀_fin⟩ := T.locallyFinite_attach2Map x₀
    obtain ⟨V₀, hV₀_sub, hV₀_open, hx₀_V₀⟩ := _root_.mem_nhds_iff.mp hU₀_nhds
    let F_fin : Finset (CritInStrip5D F a b) := hU₀_fin.toFinset
    -- Restrict to the open set `V₀` where `hSeam` is covered by the finite closed cover `{DomA} ∪ {A_set p | p ∈ F_fin}`!
    have hcov_V₀ : V₀ ⊆ DomA ∪ ⋃ p ∈ F_fin, A_set p := fun x hx => by
      by_cases hD : x ∈ DomA
      · exact Or.inl hD
      · obtain ⟨p, q, _, rfl⟩ := Set.mem_iUnion.mp (not_not.mp hD)
        have hp_fin : p ∈ F_fin := hU₀_fin.mem_toFinset.mpr ⟨T.attach2Map p q, ⟨q, rfl⟩, hV₀_sub hx⟩
        exact Or.inr (Set.mem_biUnion hp_fin ⟨q, rfl⟩)
    -- Show `ContinuousOn hSeam V₀` by closed cover of `V₀`!
    have hc_V₀ : ContinuousOn hSeam V₀ := by
      rw [continuousOn_iff_continuous_domRestrict]
      rw [continuous_iff_isClosed]
      intro S hS
      let fV : V₀ → ℝ := fun x => hSeam x.1
      have hpre : fV ⁻¹' S = (((Subtype.val : V₀ → M_a) ⁻¹' DomA) ∩ fV ⁻¹' S) ∪
          ⋃ p ∈ F_fin, (((Subtype.val : V₀ → M_a) ⁻¹' A_set p) ∩ fV ⁻¹' S) := by
        ext x
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
        have hx := hcov_V₀ x.2
        rcases hx with hD | hA
        · constructor
          · intro h; exact Or.inl ⟨hD, h⟩
          · rintro (⟨_, h⟩ | ⟨_, _, _, h⟩) <;> exact h
        · obtain ⟨p, hp, hxA⟩ := Set.mem_iUnion₂.mp hA
          constructor
          · intro h; exact Or.inr ⟨p, hp, hxA, h⟩
          · rintro (⟨_, h⟩ | ⟨_, _, _, h⟩) <;> exact h
      change IsClosed (fV ⁻¹' S)
      rw [hpre]
      refine IsClosed.union ?_ (F_fin.finite_toSet.isClosed_biUnion fun p _ => ?_)
      · have hcD : ContinuousOn fV ((Subtype.val : V₀ → M_a) ⁻¹' DomA) :=
          continuousOn_const.congr fun x hx => hhSeam_DomA x.1 hx
        exact hcD.preimage_isClosed_of_isClosed (hDomA_cl.preimage continuous_subtype_val) hS
      · have hAp_cl : IsClosed (A_set p) := (hA_emb p).isClosed_range
        have hcAp : ContinuousOn hSeam (A_set p) := by
          have hg : Continuous (fun z : A_set p => F (h2Map p ⟨((attach2 p).symm z).1, ((attach2 p).symm z).2.1⟩).1) :=
            hF_sm.continuous.comp (continuous_subtype_val.comp
              ((hh2Map_cont p).comp (((continuous_subtype_val.comp (attach2 p).symm.continuous).subtype_mk _))))
          rw [continuousOn_iff_continuous_domRestrict]
          refine hg.congr fun z => ?_
          obtain ⟨q, hq⟩ := z.2
          have hz_eq : z = attach2 p q := Subtype.ext hq.symm
          rw [hz_eq, (attach2 p).symm_apply_apply]
          exact (hhSeam_attach p q).symm
        have hcfV : ContinuousOn fV ((Subtype.val : V₀ → M_a) ⁻¹' A_set p) :=
          hcAp.comp continuous_subtype_val.continuousOn (fun _ hx => hx)
        exact hcfV.preimage_isClosed_of_isClosed (hAp_cl.preimage continuous_subtype_val) hS
    exact hc_V₀.continuousAt (hV₀_open.mem_nhds hx₀_V₀)
  -- Step 5: Universal `clObsSet D`-avoidance on `[0, hSeam x - a]` for EVERY `x : M_a`, plus `collarLo` & `collarLoHomeo`!
  have havoid_to_seam : ∀ (x : M_a) (N : ℕ), r_sm x.1 < slabCut (2 * N + 2) →
      (∀ τ ∈ Set.Icc 0 (hSeam x - a), O.Φ_N N τ x.1 ∉ clObsSet D) ∧
      (∀ τ ∈ Set.Ico 0 (hSeam x - a), O.Φ_N N τ x.1 ∉ ⋃ p', Set.range (h2MapX b D O p')) := by
    intro x N hxN
    by_cases hex : ∃ p, x ∈ A_set p
    · rcases hex with ⟨p, q, rfl⟩
      rw [hhSeam_attach p q]
      exact ⟨(hseam_flow p q).2.2 N hxN |>.1, (hseam_flow p q).2.2 N hxN |>.2.2⟩
    · have hxD : x ∈ DomA := by
        intro hmem; obtain ⟨p, q, _, rfl⟩ := Set.mem_iUnion.mp hmem; exact hex ⟨p, q, rfl⟩
      rw [hhSeam_DomA x hxD]
      have hup := T.avoid_up_not_intAttach x hxD N hxN
      refine ⟨hup.1, fun τ hτ => ?_⟩
      rintro ⟨_, ⟨p', rfl⟩, q', hq'_eq⟩
      let pr := toChim q'
      by_cases hY' : ‖pr.2.1‖ ≤ 1
      · have hmH : O.Φ_N N τ x.1 ∈ rawHandle2 D p' :=
          hq'_eq ▸ chimneyPoint_mem_rawHandle2_of_le_one D O p' pr.1 pr.2 hY'
        obtain ⟨q_a, _, hx_eq, _⟩ := (hup.2 τ ⟨hτ.1, hτ.2.le⟩ p').mp hmH
        exact hex ⟨p', q_a, hx_eq.symm⟩
      · push Not at hY'
        let M' : ℕ := max N (D.slabOf p')
        have hs' := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
          O p' pr.1 pr.2 hY'.le (N := M') (by omega)
        let θ' : unitSphere 3 := ⟨(1 / ‖pr.2.1‖) • pr.2.1, by
          rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
        let w' : Metric.closedBall (0 : Euc 2) 2 :=
          ⟨pr.1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp pr.1.2])⟩
        let z' := rawTubePt D p' w' θ'
        let τ' := (‖pr.2.1‖ - 1) * (b - F z')
        have hFz'_Icc := F_rawTubePt_mem_Icc D p' w' θ'
        have hagree' := O.agree_N N M' x.1 (b - a) hxN
          (lt_of_lt_of_le hxN (hslab_mono.monotone (by omega)))
          (by rw [x.2]) (by rw [x.2]; linarith) (by rw [x.2]; linarith) (by rw [x.2]; linarith)
          (fun s hs => by rw [Set.uIcc_of_le (by linarith)] at hs; exact fun h => hup.1 s hs (obsSet_subset_clObsSet D h))
        have htr_x := O.trap_N N x.1 (b - a) hxN (by rw [x.2]) (by rw [x.2]; linarith)
          (by rw [x.2]; linarith) (by rw [x.2]; linarith)
          (fun s hs => by rw [Set.uIcc_of_le (by linarith)] at hs; exact fun h => hup.1 s hs (obsSet_subset_clObsSet D h))
          τ (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτ.1, hτ.2.le⟩)
        have hF_τ : F (O.Φ_N N τ x.1) = a + τ := by rw [htr_x.2.1, x.2]
        have hEqM' : O.Φ_N M' τ x.1 = O.Φ_N M' τ' z' := by
          rw [← hagree' τ (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτ.1, hτ.2.le⟩), ← hq'_eq]; exact hs'.1
        have hz'_eq : z' = O.Φ_N M' (τ - τ') x.1 := by
          have h1 := congrArg (O.Φ_N M' (-τ')) hEqM'
          rw [O.ΦN_add, O.ΦN_add, neg_add_cancel, O.ΦN_zero] at h1
          rw [← h1]; congr 1; ring
        have hFz'_eq : F z' = a + τ - τ' := by
          have h1 := hs'.2.1; change F (h2MapX b D O p' q') = F z' + τ' at h1
          rw [hq'_eq, hF_τ] at h1; linarith
        have hz'_in_H : z' ∈ rawHandle2 D p' := by
          have hY1 : ‖(⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ : Metric.closedBall (0 : Euc 3) 2).1‖ = 1 :=
            mem_sphere_zero_iff_norm.mp θ'.2
          have hz'_ch := chimneyPoint_eq_rawTubePt_of_norm_eq_one D O p' pr.1
            ⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ hY1
          have hz'_eq_ch : z' = chimneyPoint b D O p' pr.1
              ⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ := by
            rw [hz'_ch]
          rw [hz'_eq_ch]
          exact chimneyPoint_mem_rawHandle2_of_le_one D O p' pr.1 _ hY1.le
        have hup' := T.avoid_up_not_intAttach x hxD M' (lt_of_lt_of_le hxN (hslab_mono.monotone (by omega)))
        obtain ⟨q_a, _, hx_eq, _⟩ := (hup'.2 (τ - τ') ⟨by linarith [hFz'_Icc.1], by linarith [hτ.2, hs'.2.2.1]⟩ p').mp (hz'_eq ▸ hz'_in_H)
        exact hex ⟨p', q_a, hx_eq.symm⟩
  -- Define `collarLoMap : M_a × Icc 0 (1/3) → W_ab`!
  have hcol_mem : ∀ (p : M_a × Set.Icc (0 : ℝ) (1 / 3)),
      let τ := (3 * p.2.1) * (hSeam p.1 - a)
      a ≤ F (O.Φ_ext τ p.1.1) ∧ F (O.Φ_ext τ p.1.1) ≤ b := by
    intro p τ
    obtain ⟨N, hN⟩ := hslab_unbdd p.1.1
    have hsb := hhSeam_bounds p.1
    have hτ_nn : 0 ≤ τ := mul_nonneg (by linarith [p.2.2.1]) (by linarith [hsb.1])
    have hτ_le : τ ≤ hSeam p.1 - a := by
      have h3t : 3 * p.2.1 ≤ 1 := by linarith [p.2.2.2]
      nlinarith [hsb.1]
    have hav := (havoid_to_seam p.1 N hN).1
    have hEq := O.Φ_ext_eq_N N p.1.1 τ hN (by rw [p.1.2]) (by rw [p.1.2]; linarith)
      (by rw [p.1.2]; linarith) (by rw [p.1.2]; linarith [hsb.2])
      (fun s hs => by rw [Set.uIcc_of_le hτ_nn] at hs; exact fun h => hav s ⟨hs.1, hs.2.trans hτ_le⟩ (obsSet_subset_clObsSet D h))
      τ (by rw [Set.uIcc_of_le hτ_nn]; exact ⟨hτ_nn, le_rfl⟩)
    have htr := O.trap_N N p.1.1 τ hN (by rw [p.1.2]) (by rw [p.1.2]; linarith)
      (by rw [p.1.2]; linarith) (by rw [p.1.2]; linarith [hsb.2])
      (fun s hs => by rw [Set.uIcc_of_le hτ_nn] at hs; exact fun h => hav s ⟨hs.1, hs.2.trans hτ_le⟩ (obsSet_subset_clObsSet D h))
      τ (by rw [Set.uIcc_of_le hτ_nn]; exact ⟨hτ_nn, le_rfl⟩)
    rw [hEq, htr.2.1, p.1.2]; exact ⟨by linarith, by linarith [hsb.2]⟩
  let collarLoMap : M_a × Set.Icc (0 : ℝ) (1 / 3) → W_ab := fun p =>
    ⟨O.Φ_ext ((3 * p.2.1) * (hSeam p.1 - a)) p.1.1, hcol_mem p⟩
  have hcol_eq_N : ∀ (p : M_a × Set.Icc (0 : ℝ) (1 / 3)) (N : ℕ),
      r_sm p.1.1 < slabCut (2 * N + 2) →
      (collarLoMap p).1 = O.Φ_N N ((3 * p.2.1) * (hSeam p.1 - a)) p.1.1 ∧
      F (collarLoMap p).1 = a + (3 * p.2.1) * (hSeam p.1 - a) := by
    intro p N hN
    have hsb := hhSeam_bounds p.1
    set τ := (3 * p.2.1) * (hSeam p.1 - a)
    have hτ_nn : 0 ≤ τ := mul_nonneg (by linarith [p.2.2.1]) (by linarith [hsb.1])
    have hτ_le : τ ≤ hSeam p.1 - a := by
      have : 3 * p.2.1 ≤ 1 := by linarith [p.2.2.2]
      nlinarith only [this, hsb.1]
    have hav := (havoid_to_seam p.1 N hN).1
    have hEq := O.Φ_ext_eq_N N p.1.1 τ hN (by rw [p.1.2]) (by rw [p.1.2]; linarith)
      (by rw [p.1.2]; linarith) (by rw [p.1.2]; linarith [hsb.2])
      (fun s hs => by rw [Set.uIcc_of_le hτ_nn] at hs; exact fun h => hav s ⟨hs.1, hs.2.trans hτ_le⟩ (obsSet_subset_clObsSet D h))
      τ (by rw [Set.uIcc_of_le hτ_nn]; exact ⟨hτ_nn, le_rfl⟩)
    have htr := O.trap_N N p.1.1 τ hN (by rw [p.1.2]) (by rw [p.1.2]; linarith)
      (by rw [p.1.2]; linarith) (by rw [p.1.2]; linarith [hsb.2])
      (fun s hs => by rw [Set.uIcc_of_le hτ_nn] at hs; exact fun h => hav s ⟨hs.1, hs.2.trans hτ_le⟩ (obsSet_subset_clObsSet D h))
      τ (by rw [Set.uIcc_of_le hτ_nn]; exact ⟨hτ_nn, le_rfl⟩)
    exact ⟨hEq, by change F (O.Φ_ext τ p.1.1) = _; rw [hEq, htr.2.1, p.1.2]⟩
  have hcol_cont : Continuous collarLoMap := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro p₀
    obtain ⟨N, hN⟩ := hslab_unbdd p₀.1.1
    have hO : IsOpen {p : M_a × Set.Icc (0 : ℝ) (1 / 3) | r_sm p.1.1 < slabCut (2 * N + 2)} :=
      isOpen_lt (hr_cont.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
    have hev : (fun p => (collarLoMap p).1) =ᶠ[𝓝 p₀]
        fun p => O.Φ_N N ((3 * p.2.1) * (hSeam p.1 - a)) p.1.1 := by
      filter_upwards [hO.mem_nhds hN] with p hp; exact (hcol_eq_N p N hp).1
    have hN_cont : Continuous (fun p : M_a × Set.Icc (0 : ℝ) (1 / 3) =>
        O.Φ_N N ((3 * p.2.1) * (hSeam p.1 - a)) p.1.1) :=
      (O.ΦN_sm N).continuous.comp
        ((((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul
          ((hhSeam_cont.comp continuous_fst).sub continuous_const))).prodMk
          (continuous_subtype_val.comp continuous_fst))
    exact hN_cont.continuousAt.congr hev.symm
  -- Exact backward recovery from any `w = collarLoMap (x, t)`:
  have hcol_back : ∀ (p : M_a × Set.Icc (0 : ℝ) (1 / 3)) (M : ℕ),
      r_sm (collarLoMap p).1 < slabCut (2 * M + 2) →
      O.Φ_N M (a - F (collarLoMap p).1) (collarLoMap p).1 = p.1.1 ∧
      r_sm p.1.1 < slabCut (2 * M + 3) := by
    intro p M hM
    obtain ⟨Nx, hNx⟩ := hslab_unbdd p.1.1
    let N : ℕ := max Nx M
    have hNx' : r_sm p.1.1 < slabCut (2 * N + 2) := lt_of_lt_of_le hNx (hslab_mono.monotone (by omega))
    have hcolN := hcol_eq_N p N hNx'
    have hsb := hhSeam_bounds p.1
    set τ := (3 * p.2.1) * (hSeam p.1 - a)
    have hτ_nn : 0 ≤ τ := mul_nonneg (by linarith [p.2.2.1]) (by linarith [hsb.1])
    have hτ_le : τ ≤ hSeam p.1 - a := by
      have : 3 * p.2.1 ≤ 1 := by linarith [p.2.2.2]
      nlinarith only [this, hsb.1]
    have havN := (havoid_to_seam p.1 N hNx').1
    have hav_back_N : ∀ s ∈ Set.uIcc 0 (-τ), O.Φ_N N s (collarLoMap p).1 ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge (by linarith)] at hs
      rw [hcolN.1, O.ΦN_add]
      exact fun h => havN (s + τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (obsSet_subset_clObsSet D h)
    have hagree := O.agree_N N M (collarLoMap p).1 (-τ)
      (lt_of_lt_of_le hM (hslab_mono.monotone (by omega))) hM
      (collarLoMap p).2.1 (collarLoMap p).2.2
      (by rw [hcolN.2]; linarith) (by rw [hcolN.2]; linarith) hav_back_N
    have hav_back_M : ∀ s ∈ Set.uIcc 0 (-τ), O.Φ_N M s (collarLoMap p).1 ∉ obsSet D := fun s hs => by
      rw [← hagree s hs]; exact hav_back_N s hs
    have htrM := O.trap_N M (collarLoMap p).1 (-τ) hM (collarLoMap p).2.1 (collarLoMap p).2.2
      (by rw [hcolN.2]; linarith) (by rw [hcolN.2]; linarith) hav_back_M (-τ) Set.right_mem_uIcc
    have hF_neg : a - F (collarLoMap p).1 = -τ := by rw [hcolN.2]; ring
    have hrec : O.Φ_N M (-τ) (collarLoMap p).1 = p.1.1 := by
      rw [← hagree (-τ) Set.right_mem_uIcc, hcolN.1, O.ΦN_add, neg_add_cancel, O.ΦN_zero]
    rw [hF_neg, hrec]
    exact ⟨rfl, hrec ▸ htrM.1⟩
  have hcol_inj : Function.Injective collarLoMap := by
    intro p₁ p₂ hEq
    obtain ⟨M, hM⟩ := hslab_unbdd (collarLoMap p₁).1
    have hb1 := hcol_back p₁ M hM
    have hb2 := hcol_back p₂ M (hEq ▸ hM)
    have hx_eq : p₁.1 = p₂.1 := Subtype.ext (by rw [← hb1.1, ← hb2.1, hEq])
    have hF1 := (hcol_eq_N p₁ (M + 1) (lt_trans hb1.2 (hslab_mono (by omega)))).2
    have hF2 := (hcol_eq_N p₂ (M + 1) (lt_trans hb2.2 (hslab_mono (by omega)))).2
    rw [hEq, hx_eq] at hF1
    have hsb := hhSeam_bounds p₂.1
    have ht_eq : p₁.2 = p₂.2 := Subtype.ext (by nlinarith [hsb.1])
    exact Prod.ext hx_eq ht_eq
  let collarLo : Set W_ab := Set.range collarLoMap
  have hcol_closed : IsClosed collarLo := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro w₀ hw₀
    obtain ⟨M, hM⟩ := hslab_unbdd w₀.1
    let K_M : Set M_a := {x : M_a | r_sm x.1 ≤ slabCut (2 * M + 3)}
    have hKM_cpt : IsCompact K_M := by
      have hK_X : IsCompact {x : X | r_sm x ≤ slabCut (2 * M + 3) ∧ F x = a} :=
        (hK_cpt (2 * M + 3)).of_isClosed_subset
          ((isClosed_le hr_cont continuous_const).inter (isClosed_eq hF_sm.continuous continuous_const))
          (fun x hx => ⟨hx.1, hx.2.symm.le, hx.2.symm ▸ (hav.le.trans hvb.le)⟩)
      have himg : ((Subtype.val : M_a → X) '' K_M) = {x : X | r_sm x ≤ slabCut (2 * M + 3) ∧ F x = a} := by
        ext x; constructor
        · rintro ⟨⟨z, hz⟩, hzr, rfl⟩; exact ⟨hzr, hz⟩
        · rintro ⟨hxr, hxF⟩; exact ⟨⟨x, hxF⟩, hxr, rfl⟩
      exact (Topology.IsInducing.subtypeVal'.isCompact_iff).mpr (himg.symm ▸ hK_X)
    have hImg_closed : IsClosed (collarLoMap '' (K_M ×ˢ Set.univ)) :=
      (hKM_cpt.prod isCompact_univ).image hcol_cont |>.isClosed
    let U_M : Set W_ab := {w : W_ab | r_sm w.1 < slabCut (2 * M + 2)} \ (collarLoMap '' (K_M ×ˢ Set.univ))
    have hUM_open : IsOpen U_M :=
      (isOpen_lt (hr_cont.comp continuous_subtype_val) continuous_const).sdiff hImg_closed
    have hw₀_UM : w₀ ∈ U_M := ⟨hM, fun ⟨p, _, hp_eq⟩ => hw₀ ⟨p, hp_eq⟩⟩
    refine Filter.mem_of_superset (hUM_open.mem_nhds hw₀_UM) fun w hw => ?_
    rintro ⟨p, rfl⟩
    exact hw.2 ⟨p, ⟨(hcol_back p M hw.1).2.le, Set.mem_univ _⟩, rfl⟩
  let collarLoTo : collarLo → M_a × Set.Icc (0 : ℝ) (1 / 3) := fun w => w.2.choose
  have hcolTo_spec : ∀ w : collarLo, collarLoMap (collarLoTo w) = w.1 := fun w => w.2.choose_spec
  have hcolTo_cont : Continuous collarLoTo := by
    rw [continuous_iff_continuousAt]
    intro w₀
    obtain ⟨M, hM⟩ := hslab_unbdd w₀.1.1
    have hO : IsOpen {w : collarLo | r_sm w.1.1 < slabCut (2 * M + 2)} :=
      isOpen_lt (hr_cont.comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    let g_fst : collarLo → M_a := fun w =>
      if hw : F (O.Φ_N M (a - F w.1.1) w.1.1) = a then ⟨O.Φ_N M (a - F w.1.1) w.1.1, hw⟩
      else (collarLoTo w).1
    have hg_eq : ∀ w : collarLo, r_sm w.1.1 < slabCut (2 * M + 2) →
        (collarLoTo w).1.1 = O.Φ_N M (a - F w.1.1) w.1.1 ∧
        (collarLoTo w).2.1 = (F w.1.1 - a) / (3 * (hSeam (collarLoTo w).1 - a)) := by
      intro w hwM
      have hspec := hcolTo_spec w
      have hb := hcol_back (collarLoTo w) M (hspec.symm ▸ hwM)
      have hF := (hcol_eq_N (collarLoTo w) (M + 1) (lt_trans hb.2 (hslab_mono (by omega)))).2
      rw [hspec] at hb hF
      refine ⟨hb.1.symm, ?_⟩
      have hsb := hhSeam_bounds (collarLoTo w).1
      have hden : 3 * (hSeam (collarLoTo w).1 - a) ≠ 0 := by linarith [hsb.1]
      rw [eq_div_iff hden]; linarith
    have hfst_cont : ContinuousAt (fun w : collarLo => (collarLoTo w).1) w₀ := by
      rw [show ContinuousAt (fun w : collarLo => (collarLoTo w).1) w₀ ↔
            ContinuousAt (fun w : collarLo => (collarLoTo w).1.1) w₀ from
          Topology.IsInducing.subtypeVal'.continuousAt_iff]
      have hev : (fun w : collarLo => (collarLoTo w).1.1) =ᶠ[𝓝 w₀]
          fun w : collarLo => O.Φ_N M (a - F w.1.1) w.1.1 := by
        filter_upwards [hO.mem_nhds hM] with w hw; exact (hg_eq w hw).1
      exact (((O.ΦN_sm M).continuous.comp
        ((continuous_const.sub (hF_sm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))).prodMk
          (continuous_subtype_val.comp continuous_subtype_val))).continuousAt).congr hev.symm
    have hsnd_cont : ContinuousAt (fun w : collarLo => (collarLoTo w).2) w₀ := by
      rw [show ContinuousAt (fun w : collarLo => (collarLoTo w).2) w₀ ↔
            ContinuousAt (fun w : collarLo => (collarLoTo w).2.1) w₀ from
          Topology.IsInducing.subtypeVal'.continuousAt_iff]
      have hev : (fun w : collarLo => (collarLoTo w).2.1) =ᶠ[𝓝 w₀]
          fun w : collarLo => (F w.1.1 - a) / (3 * (hSeam (collarLoTo w).1 - a)) := by
        filter_upwards [hO.mem_nhds hM] with w hw; exact (hg_eq w hw).2
      have hden_ne : 3 * (hSeam (collarLoTo w₀).1 - a) ≠ 0 := by linarith [(hhSeam_bounds (collarLoTo w₀).1).1]
      exact ((((hF_sm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).sub continuous_const).continuousAt).div
        (continuousAt_const.mul ((hhSeam_cont.continuousAt.comp hfst_cont).sub continuousAt_const)) hden_ne).congr hev.symm
    exact hfst_cont.prodMk hsnd_cont
  let collarLoHomeo : collarLo ≃ₜ (M_a × Set.Icc (0 : ℝ) (1 / 3)) :=
    { toFun := collarLoTo
      invFun := fun p => ⟨collarLoMap p, p, rfl⟩
      left_inv := fun w => Subtype.ext (hcolTo_spec w)
      right_inv := fun p => hcol_inj (hcolTo_spec ⟨collarLoMap p, p, rfl⟩)
      continuous_toFun := hcolTo_cont
      continuous_invFun := hcol_cont.subtype_mk _ }
  -- Step 6: Covering `cover_lo : collarLo ∪ ⋃ p, H2 p = Set.univ`!
  -- Step 6: Covering `cover_lo : collarLo ∪ ⋃ p, H2 p = Set.univ`!
  have hcover_lo : collarLo ∪ ⋃ p, H2 p = Set.univ := by
    ext w
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hH : ∃ p, w ∈ H2 p
    · exact Or.inr hH
    · left
      by_cases hCh : ∃ p, ∃ X' Y', chimneyPoint b D O p X' Y' = w.1
      · rcases hCh with ⟨p, X', Y', hw_ch⟩
        have hgt : aMax ‖Y'.1‖ < ‖X'.1‖ := by
          by_contra hle; push Not at hle
          obtain ⟨q, hq⟩ := (mem_range_toChim X' Y').mpr hle
          exact hH ⟨p, q, Subtype.ext (by change chimneyPoint b D O p (toChim q).1 (toChim q).2 = w.1; rw [hq, hw_ch])⟩
        obtain ⟨q_r, N, hNx', hw_flow, hw_le⟩ :=
          cover_lo_chimney_5d hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb T p X' Y' hw_ch hgt
        let x_a : M_a := T.attach2Map p q_r
        have hsb := hhSeam_bounds x_a
        have hw_le_s : F w.1 ≤ hSeam x_a := by rwa [hhSeam_attach p q_r]
        let t_w : Set.Icc (0 : ℝ) (1 / 3) := ⟨(F w.1 - a) / (3 * (hSeam x_a - a)),
          div_nonneg (by linarith [w.2.1]) (by linarith [hsb.1]),
          (div_le_iff₀ (by linarith [hsb.1])).mpr (by linarith)⟩
        refine ⟨(x_a, t_w), Subtype.ext ?_⟩
        rw [(hcol_eq_N (x_a, t_w) N hNx').1]
        have hmul : (3 * t_w.1) * (hSeam x_a - a) = F w.1 - a := by
          dsimp only [t_w]; field_simp [(show hSeam x_a - a ≠ 0 by linarith [hsb.1])]
        rw [hmul]; exact hw_flow
      · obtain ⟨M, x_a, hM, hx_r, hno_raw, hav_dn, hx_eq_M⟩ :=
          cover_lo_exterior_5d hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O w.2.1 w.2.2 hCh
        have hFw_le_seam : F w.1 ≤ hSeam x_a := by
          by_cases hex : ∃ p, x_a ∈ A_set p
          · rcases hex with ⟨p, q, hq_eq⟩
            have hFw_lt_ve : F w.1 < v - D.ε p := by
              by_contra hge; push Not at hge
              let M' : ℕ := max (M + 1) (D.slabOf p)
              have hagree := O.agree_N M M' w.1 (a - F w.1) hM (lt_of_lt_of_le hM (hslab_mono.monotone (by omega)))
                w.2.1 w.2.2 (by linarith) (by linarith) hav_dn
              have hzA_r' : r_sm (rawAttachPt D p q) < slabCut (2 * M' + 2) := by
                have hm : rawAttachPt D p q ∈ rawHandle2 D p :=
                  ⟨_, ⟨_, ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).2, rfl⟩, rfl⟩
                rcases rawHandle2_sub_halfBall D p hm with ⟨u, hu, hu_eq⟩
                exact lt_of_lt_of_le (wallFreeSlabOn_lt_slabCut hδ_pos
                  (D.BR_sub_slab p ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), hu_eq⟩))
                  (hslab_mono.monotone (by omega))
              have hdn_p := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzA_r'
              have hFzA := F_rawAttachPt D p q
              have hε1 : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
              have hε2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
              have hx_p : x_a.1 = O.Φ_N M' (a - (v - D.ε p)) (rawAttachPt D p q) := by
                rw [← hq_eq, T.attach2Map_val p q]
                exact O.Φ_ext_eq_N M' (rawAttachPt D p q) (a - (v - D.ε p)) hzA_r'
                  (by rw [hFzA]; linarith [D.ε_pos p]) (by rw [hFzA]; linarith [D.ε_pos p])
                  (by rw [hFzA]; linarith) (by rw [hFzA]; linarith)
                  (fun s hs => by rw [Set.uIcc_of_ge hdn_p.1] at hs; exact fun h => hdn_p.2.1 s hs (obsSet_subset_clObsSet D h))
                  _ Set.right_mem_uIcc
              have hhit_raw : O.Φ_N M ((v - D.ε p) - F w.1) w.1 = rawAttachPt D p q := by
                rw [hagree ((v - D.ε p) - F w.1) (by rw [Set.uIcc_of_ge (by linarith [w.2.1])]; exact ⟨by linarith [D.ε_pos p], by linarith⟩)]
                have h1 : x_a.1 = O.Φ_N M' (a - F w.1) w.1 := hx_eq_M.trans (hagree (a - F w.1) Set.right_mem_uIcc)
                have h2 : O.Φ_N M' ((v - D.ε p) - a) x_a.1 = rawAttachPt D p q := by
                  rw [hx_p, O.ΦN_add, show v - D.ε p - a + (a - (v - D.ε p)) = 0 by ring, O.ΦN_zero]
                rw [← h2, h1, O.ΦN_add]; congr 1; ring
              exact hno_raw ((v - D.ε p) - F w.1) ⟨by linarith [D.ε_pos p], by linarith⟩
                (Set.mem_iUnion.mpr ⟨p, hhit_raw ▸ ⟨_, ⟨_, ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).2, rfl⟩, rfl⟩⟩)
            have hseam_ge : v - D.ε p ≤ hSeam x_a := by
              rw [← hq_eq, hhSeam_attach p q]
              change v - D.ε p ≤ F (chimneyPoint b D O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2)
              by_cases hY' : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ ≤ 1
              · exact (rawHandle2_F_bounds D p (chimneyPoint_mem_rawHandle2_of_le_one D O p _ _ hY')).1
              · push Not at hY'
                have hs := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
                  O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 hY'.le (N := D.slabOf p) (by omega)
                rw [hs.2.1]
                let θ' : unitSphere 3 := ⟨(1 / ‖(toChim ⟨q.1, q.2.1⟩).2.1‖) • (toChim ⟨q.1, q.2.1⟩).2.1, by
                  rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
                    abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
                let w' : Metric.closedBall (0 : Euc 2) 2 :=
                  ⟨(toChim ⟨q.1, q.2.1⟩).1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (toChim ⟨q.1, q.2.1⟩).1.2])⟩
                have hFz := F_rawTubePt D p w' θ'
                have hw1 : ‖w'.1‖ ≤ 1 := mem_closedBall_zero_iff.mp (toChim ⟨q.1, q.2.1⟩).1.2
                have hwsq : ‖w'.1‖ ^ 2 ≤ 1 := by nlinarith only [hw1, norm_nonneg w'.1]
                nlinarith only [hFz, hwsq, hs.2.2.1, D.ε_pos p]
            linarith
          · unfold hSeam; rw [dite_eq_right hex]; exact w.2.2
        have hsb := hhSeam_bounds x_a
        let t_w : Set.Icc (0 : ℝ) (1 / 3) := ⟨(F w.1 - a) / (3 * (hSeam x_a - a)),
          div_nonneg (by linarith [w.2.1]) (by linarith [hsb.1]),
          (div_le_iff₀ (by linarith [hsb.1])).mpr (by linarith)⟩
        refine ⟨(x_a, t_w), Subtype.ext ?_⟩
        rw [(hcol_eq_N (x_a, t_w) (M + 1) hx_r).1]
        have hmul : (3 * t_w.1) * (hSeam x_a - a) = F w.1 - a := by
          dsimp only [t_w]; field_simp [(show hSeam x_a - a ≠ 0 by linarith [hsb.1])]
        rw [hmul]
        have hagree := O.agree_N M (M + 1) w.1 (a - F w.1) hM (lt_trans hM (hslab_mono (by omega)))
          w.2.1 w.2.2 (by linarith) (by linarith) hav_dn
        have hx_M1 : x_a.1 = O.Φ_N (M + 1) (a - F w.1) w.1 := hx_eq_M.trans (hagree (a - F w.1) Set.right_mem_uIcc)
        rw [hx_M1, O.ΦN_add, show F w.1 - a + (a - F w.1) = 0 by ring, O.ΦN_zero]
  -- Step 7: Assemble `Lower2HandleCobordism5D` and verify ALL remaining fields of `Morse2LayerPackage5D`!
  let topEmb : M_b → W_ab := fun y => ⟨y.1, by rw [y.2]; exact hav.le.trans hvb.le, by rw [y.2]⟩
  have htopEmb_cont : Continuous topEmb := continuous_subtype_val.subtype_mk _
  have hh2_attach_eq : ∀ (p : CritInStrip5D F a b) (q : ModelA2),
      ((h2Chart p).symm ⟨q.1, q.2.1⟩).1 =
        (collarLoHomeo.symm ((attach2 p q).1, ⟨1 / 3, by norm_num, le_rfl⟩)).1 := by
    intro p q
    apply Subtype.ext
    change (h2Map p ⟨q.1, q.2.1⟩).1 = (collarLoMap (T.attach2Map p q, ⟨1 / 3, by norm_num, le_rfl⟩)).1
    obtain ⟨N, hN⟩ := hslab_unbdd (T.attach2Map p q).1
    rw [(hcol_eq_N (T.attach2Map p q, ⟨1 / 3, by norm_num, le_rfl⟩) N hN).1, hhSeam_attach p q]
    have hmul : (3 * (1 / 3 : ℝ)) * (F (h2Map p ⟨q.1, q.2.1⟩).1 - a) = F (h2Map p ⟨q.1, q.2.1⟩).1 - a := by ring
    rw [hmul]
    exact ((hseam_flow p q).2.2 N hN).2.1.symm
  let hlo : Lower2HandleCobordism5D W_ab M_a M_b (CritInStrip5D F a b) :=
    { collarLo := collarLo
      isClosed_collarLo := hcol_closed
      collarLoHomeo := collarLoHomeo
      H2 := H2
      isClosed_H2 := fun p => (hh2_emb p).isClosed_range
      disjoint_H2 := fun p₁ p₂ hne => by
        change Disjoint (H2 p₁) (H2 p₂)
        rw [Set.disjoint_left]
        rintro w ⟨q₁, rfl⟩ ⟨q₂, hEq⟩
        exact Set.disjoint_left.mp (disjoint_chimneyPoint hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb T hne)
          ⟨toChim q₁, rfl⟩ ⟨toChim q₂, congrArg Subtype.val hEq⟩
      locallyFinite_H2 := fun w => by
        obtain ⟨U, hU_nhds, hU_fin⟩ := locallyFinite_chimneyPoint hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O w.1
        refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU_nhds, hU_fin.subset fun p hp => ?_⟩
        rcases hp with ⟨z, ⟨q, rfl⟩, hzU⟩
        exact ⟨(h2Map p q).1, ⟨toChim q, rfl⟩, hzU⟩
      h2Chart := h2Chart
      cover_lo := hcover_lo
      A := A_set
      isClosed_A := fun p => (hA_emb p).isClosed_range
      disjoint_A := T.disjoint_attach2Map
      locallyFinite_A := T.locallyFinite_attach2Map
      attach2 := attach2
      h2_attach_eq := hh2_attach_eq
      topEmb := topEmb
      continuous_topEmb := htopEmb_cont
      belt2 := T.belt2Map
      continuous_belt2 := fun p => by
        have hcont : Continuous (fun q : ModelBelt2 => T.loTube p
            (⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1, by
              rw [mem_closedBall_zero_iff]; linarith [mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.2]⟩,
             ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1,
              (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr q.2⟩)) := by
          refine (T.continuous_loTube p).comp (Continuous.prodMk ?_ ?_)
          · exact continuous_mk_fst_of_comp (e := modelH2ToDiskCap one_pos) (modelH2ToDiskCap one_pos).continuous
              (continuous_subtype_val.subtype_mk _) _
          · exact continuous_mk_snd_of_comp (e := modelH2ToDiskCap one_pos) (modelH2ToDiskCap one_pos).continuous
              (continuous_subtype_val.subtype_mk _) _
        exact hcont.congr fun q => (T.belt2Map_eq_loTube p q).symm
      topEmb_belt2 := fun p q => Subtype.ext (hh2_belt_val p q).symm }
  refine ⟨{
    lo := hlo
    topEmb_val := fun _ => rfl
    attach2_val := fun _ _ => rfl
    belt2_eq := rfl
    collarLo_bot_val := fun x => by
      obtain ⟨N, hN⟩ := hslab_unbdd x.1
      change (collarLoMap (x, ⟨0, le_rfl, by norm_num⟩)).1 = x.1
      rw [(hcol_eq_N (x, ⟨0, le_rfl, by norm_num⟩) N hN).1]
      simp [O.ΦN_zero]
    loFlow_collar := fun m => by
      apply Subtype.ext
      change (T.loFlow m).1.1 = (collarLoMap (m.1, ⟨1 / 3, by norm_num, le_rfl⟩)).1
      rw [T.loFlow_val m]
      change O.Φ_ext (b - a) m.1.1 = O.Φ_ext ((3 * (1 / 3 : ℝ)) * (hSeam m.1 - a)) m.1.1
      rw [hhSeam_DomA m.1 m.2]; ring_nf
    lo_inter_collar_H2 := fun p m t q hEq => by
      obtain ⟨N, hN⟩ := hslab_unbdd m.1
      have hcolN := hcol_eq_N (m, t) N hN
      have hsb := hhSeam_bounds m
      have ht_eq : t.1 = 1 / 3 := by
        by_contra hne
        have hlt : t.1 < 1 / 3 := lt_of_le_of_ne t.2.2 hne
        have hτ_lt : (3 * t.1) * (hSeam m - a) < hSeam m - a := by nlinarith [hsb.1]
        have hτ_nn : 0 ≤ (3 * t.1) * (hSeam m - a) := mul_nonneg (by linarith [t.2.1]) (by linarith [hsb.1])
        have hnot := (havoid_to_seam m N hN).2 _ ⟨hτ_nn, hτ_lt⟩
        apply hnot
        refine Set.mem_iUnion.mpr ⟨p, q, ?_⟩
        rw [← hcolN.1]; exact (congrArg Subtype.val hEq).symm
      -- Now `t.1 = 1 / 3`!
      by_cases hex : ∃ p₀, m ∈ A_set p₀
      · rcases hex with ⟨p₀, q₀, rfl⟩
        have hcol_h2 : (collarLoHomeo.symm (T.attach2Map p₀ q₀, t)).1 = h2Map p₀ ⟨q₀.1, q₀.2.1⟩ := by
          have ht' : t = ⟨1 / 3, by norm_num, le_rfl⟩ := Subtype.ext ht_eq
          rw [ht']; exact (hh2_attach_eq p₀ q₀).symm
        have hEq2 : h2Map p₀ ⟨q₀.1, q₀.2.1⟩ = h2Map p q := hcol_h2.symm.trans hEq
        have hp_eq : p₀ = p := by
          by_contra hne
          exact Set.disjoint_left.mp (disjoint_chimneyPoint hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb T hne)
            ⟨toChim ⟨q₀.1, q₀.2.1⟩, rfl⟩ ⟨toChim q, (congrArg Subtype.val hEq2).symm⟩
        subst hp_eq
        have hq_eq : (⟨q₀.1, q₀.2.1⟩ : ModelH2) = q := hh2Map_inj p₀ hEq2
        have hA : q.1 ∈ ModelA2 := by rw [← congrArg Subtype.val hq_eq]; exact q₀.2
        refine ⟨hA, ht_eq, ?_⟩
        rw [hattach2_val p₀ ⟨q.1, hA⟩]
        congr 1; exact Subtype.ext (congrArg (Subtype.val : ModelH2 → _) hq_eq)
      · -- `m ∉ ⋃ p₀, A_set p₀` ⇒ `m ∈ DomA`, so `t = 1/3` puts `collarLoMap (m, t)` at `T.loFlow m ∈ M_b`, impossible!
        have hmD : m ∈ DomA := by
          intro hmem; obtain ⟨p₀, q₀, _, rfl⟩ := Set.mem_iUnion.mp hmem; exact hex ⟨p₀, q₀, rfl⟩
        have hEq_val : (collarLoMap (m, t)).1 = h2MapX b D O p q := congrArg Subtype.val hEq
        have hFb : F (h2MapX b D O p q) = b := by
          rw [← hEq_val, hcolN.2, ht_eq, hhSeam_DomA m hmD]; ring
        have hB : q.1 ∈ ModelBelt2 := (hh2_F_eq_b_iff p q).mp hFb
        have hFlow_eq : (T.loFlow ⟨m, hmD⟩).1 = T.belt2Map p ⟨q.1, hB⟩ := by
          apply Subtype.ext
          rw [T.loFlow_val ⟨m, hmD⟩, ← hh2_belt_val p ⟨q.1, hB⟩]
          have hEq_val' : (collarLoMap (m, t)).1 = h2MapX b D O p ⟨q.1, hB.1⟩ := hEq_val
          rw [← hEq_val']
          change O.Φ_ext (b - a) m.1 = O.Φ_ext ((3 * t.1) * (hSeam m - a)) m.1
          rw [ht_eq, hhSeam_DomA m hmD]; ring_nf
        have hA : q.1 ∈ ModelA2 := by
          by_contra hnotA
          exact (T.loFlow ⟨m, hmD⟩).2 (Set.mem_iUnion.mpr ⟨p, ⟨q.1, hB⟩, hnotA, hFlow_eq.symm⟩)
        have hAtt_D : T.attach2Map p ⟨q.1, hA⟩ ∈ DomA := by
          rintro hmem
          obtain ⟨p', q', hnotB', hEq'⟩ := Set.mem_iUnion.mp hmem
          have hp' : p' = p := by
            by_contra hne
            exact Set.disjoint_left.mp (T.disjoint_attach2Map hne) ⟨q', rfl⟩ ⟨⟨q.1, hA⟩, hEq'.symm⟩
          subst hp'
          have hqq' : q' = ⟨q.1, hA⟩ := T.injective_attach2Map p' hEq'
          exact hnotB' (hqq' ▸ hB)
        have hm_eq : m = T.attach2Map p ⟨q.1, hA⟩ := by
          have h1 : T.loFlow ⟨m, hmD⟩ = T.loFlow ⟨T.attach2Map p ⟨q.1, hA⟩, hAtt_D⟩ :=
            Subtype.ext (hFlow_eq.trans (T.loFlow_corner p ⟨q.1, hA⟩ hB hAtt_D).symm)
          exact congrArg Subtype.val (T.loFlow.injective h1)
        exact (hex ⟨p, ⟨q.1, hA⟩, hm_eq.symm⟩).elim
    lo_inter_top_collar := fun m₀ t m hEq => by
      obtain ⟨N, hN⟩ := hslab_unbdd m₀.1
      have hcolN := hcol_eq_N (m₀, t) N hN
      have hsb := hhSeam_bounds m₀
      have hEq_val : (collarLoMap (m₀, t)).1 = m.1 := congrArg Subtype.val hEq
      have hFb : a + (3 * t.1) * (hSeam m₀ - a) = b := by
        rw [← hcolN.2, hEq_val]; exact m.2
      have h3t_le : 3 * t.1 ≤ 1 := by linarith [t.2.2]
      have ht_eq : t.1 = 1 / 3 := by nlinarith [hsb.1, hsb.2]
      have hSeam_b : hSeam m₀ = b := by rw [ht_eq] at hFb; linarith
      have hm₀_D : m₀ ∈ DomA := by
        intro hmem
        obtain ⟨p, q, hnotB, rfl⟩ := Set.mem_iUnion.mp hmem
        rw [hhSeam_attach p q] at hSeam_b
        exact hnotB ((hh2_F_eq_b_iff p ⟨q.1, q.2.1⟩).mp hSeam_b)
      refine ⟨ht_eq, hm₀_D, Subtype.ext ?_⟩
      rw [T.loFlow_val ⟨m₀, hm₀_D⟩, ← hEq_val]
      change O.Φ_ext ((3 * t.1) * (hSeam m₀ - a)) m₀.1 = O.Φ_ext (b - a) m₀.1
      rw [ht_eq, hSeam_b]; ring_nf
    lo_inter_top_H2 := fun p m q hEq => by
      have hEq_val : m.1 = h2MapX b D O p q := congrArg Subtype.val hEq
      have hFb : F (h2MapX b D O p q) = b := by rw [← hEq_val]; exact m.2
      have hB : q.1 ∈ ModelBelt2 := (hh2_F_eq_b_iff p q).mp hFb
      refine ⟨hB, Subtype.ext ?_⟩
      change m.1 = (T.belt2Map p ⟨q.1, hB⟩).1
      have hEq_val' : m.1 = h2MapX b D O p ⟨q.1, hB.1⟩ := hEq_val
      rw [← hh2_belt_val p ⟨q.1, hB⟩, hEq_val']
    collarLo_spread := fun x t => by
      change |r_sm (O.Φ_ext ((3 * t.1) * (hSeam x - a)) x.1) - r_sm x.1| ≤ D.spreadBound
      exact O.Φ_ext_spread _ _
    h2_spread := fun p q => by
      change |r_sm (chimneyPoint b D O p (toChim q).1 (toChim q).2) - r_sm p.1| ≤
        D.spreadBound + 1 / 8
      by_cases hY : ‖(toChim q).2.1‖ ≤ 1
      · obtain ⟨u, hu, he⟩ :=
          rawHandle2_sub_halfBall D p (chimneyPoint_mem_rawHandle2_of_le_one D O p (toChim q).1 (toChim q).2 hY)
        have hn := D.BR_near p _ ⟨u, Metric.closedBall_subset_closedBall
          (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), he⟩
        linarith [D.spreadBound_nonneg]
      · let θ : unitSphere 3 := ⟨(1 / ‖(toChim q).2.1‖) • (toChim q).2.1, by
          rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos one_pos (by linarith [lt_of_not_ge hY])), one_div,
            inv_mul_cancel₀ (by linarith [lt_of_not_ge hY])]⟩
        let w : Metric.closedBall (0 : Euc 2) 2 :=
          ⟨(toChim q).1.1, mem_closedBall_zero_iff.mpr (by
            linarith [mem_closedBall_zero_iff.mp (toChim q).1.2])⟩
        let z := rawTubePt D p w θ
        let τ := (‖(toChim q).2.1‖ - 1) * (b - F z)
        have hch : chimneyPoint b D O p (toChim q).1 (toChim q).2 = O.Φ_ext τ z := by
          unfold chimneyPoint
          rw [dite_eq_right hY]
        rw [hch]
        have hz := D.BR_near p z ⟨_, Metric.closedBall_subset_closedBall
          (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w θ)), rfl⟩
        linarith [abs_sub_le (r_sm (O.Φ_ext τ z)) (r_sm z) (r_sm p.1), O.Φ_ext_spread τ z] }⟩

end Pure2HandleLayer5D

section Upper3DualityHelpers5D

/-- Index permutation `Fin 5 ≃ Fin 5` moving coordinates `(3, 4)` to `(0, 1)` and `(0, 1, 2)` to
`(2, 3, 4)`. -/
private def perm23Fin5 : Fin 5 ≃ Fin 5 where
  toFun := ![3, 4, 0, 1, 2]
  invFun := ![2, 3, 4, 0, 1]
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun i => by fin_cases i <;> rfl

/-- Orthogonal coordinate-permutation linear equivalence `Euc 5 ≃L[ℝ] Euc 5` satisfying
`morseQuad 2 5 (swapEuc23 y) = -morseQuad 3 5 y`. -/
private def swapEuc23 : Euc5 ≃L[ℝ] Euc5 :=
  ({ toFun := fun y => WithLp.toLp 2 (fun i : Fin 5 => y (perm23Fin5 i))
     invFun := fun z => WithLp.toLp 2 (fun i : Fin 5 => z (perm23Fin5.symm i))
     left_inv := fun y => by
       ext i
       change y (perm23Fin5 (perm23Fin5.symm i)) = y i
       rw [perm23Fin5.apply_symm_apply]
     right_inv := fun z => by
       ext i
       change z (perm23Fin5.symm (perm23Fin5 i)) = z i
       rw [perm23Fin5.symm_apply_apply]
     map_add' := fun _ _ => by ext i; rfl
     map_smul' := fun _ _ => by ext i; rfl } : Euc5 ≃ₗ[ℝ] Euc5).toContinuousLinearEquiv

private lemma morseQuad_2_swapEuc23 (y : Euc5) :
    morseQuad 2 5 (swapEuc23 y) = -morseQuad 3 5 y := by
  unfold morseQuad
  have h1 : ∑ i : Fin 5 with i.1 < 2, (swapEuc23 y i) ^ 2 = (y 3) ^ 2 + (y 4) ^ 2 := by
    rw [Finset.sum_filter, Fin.sum_univ_five]
    simp [swapEuc23, perm23Fin5]
  have h2 : ∑ i : Fin 5 with 2 ≤ i.1, (swapEuc23 y i) ^ 2 =
      (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 := by
    rw [Finset.sum_filter, Fin.sum_univ_five]
    simp [swapEuc23, perm23Fin5]
  have h3 : ∑ i : Fin 5 with i.1 < 3, (y i) ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 := by
    rw [Finset.sum_filter, Fin.sum_univ_five]
    simp
  have h4 : ∑ i : Fin 5 with 3 ≤ i.1, (y i) ^ 2 = (y 3) ^ 2 + (y 4) ^ 2 := by
    rw [Finset.sum_filter, Fin.sum_univ_five]
    simp
  rw [h1, h2, h3, h4]
  ring

private lemma mfderivReal_neg_5d
    {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F) (x : X) (v : TangentSpace (𝓘(ℝ, Euc5)) x) :
    mfderivReal 5 (fun y => -F y) x v = -mfderivReal 5 F x v := by
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) x
    (f := F) (g := fun t : ℝ => -t)
    (mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id.neg)
    ((hF_sm x).mdifferentiableAt (by simp))
  have hneg_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (F x) =
      fderiv ℝ (fun t : ℝ => -t) (F x) := by
    have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (F x) :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id.neg
    ext
    simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]
    rfl
  have h1 : mfderivReal 5 ((fun t : ℝ => -t) ∘ F) x v =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (F x) (mfderivReal 5 F x v) : ℝ) :=
    congrArg (fun L => (L v : ℝ)) hcomp
  have hstep : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (F x) (mfderivReal 5 F x v) : ℝ) =
      fderiv ℝ (fun t : ℝ => -t) (F x) (mfderivReal 5 F x v) :=
    congrArg (fun L => (L (mfderivReal 5 F x v) : ℝ)) hneg_d
  have h2 : fderiv ℝ (fun t : ℝ => -t) (F x) (mfderivReal 5 F x v) = -mfderivReal 5 F x v := by
    have hd : HasDerivAt (fun t : ℝ => -t) (-1) (F x) := (hasDerivAt_id (F x)).neg
    rw [hd.hasFDerivAt.fderiv]; simp
  exact h1.trans (hstep.trans h2)

private lemma isCriticalPt_neg_iff_5d
    {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F) (x : X) :
    IsCriticalPt 5 (fun y => -F y) x ↔ IsCriticalPt 5 F x := by
  rw [← mfderivReal_eq_zero_iff 5, ← mfderivReal_eq_zero_iff 5]
  constructor <;> intro h <;> ext v
  · have hv := congrArg (fun L => L v) h
    simp only [_root_.zero_apply] at hv ⊢
    have := mfderivReal_neg_5d hF_sm x v
    linarith
  · have hv := congrArg (fun L => L v) h
    simp only [_root_.zero_apply] at hv ⊢
    rw [mfderivReal_neg_5d hF_sm x v, hv, neg_zero]

private lemma neg_vf_lieDeriv_neg_5d
    {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    (X_vf : SmoothVectorField 5 X) {F : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F) (x : X) :
    X_vf.neg.lieDeriv (fun y => -F y) x = X_vf.lieDeriv F x := by
  have h1 : X_vf.neg.lieDeriv (fun y => -F y) x = -(X_vf.lieDeriv (fun y => -F y) x) := by
    unfold SmoothVectorField.neg; rw [SmoothVectorField.lieDeriv_smul]; ring
  rw [h1]
  change -(mfderivReal 5 (fun y => -F y) x (X_vf.toFun x)) = mfderivReal 5 F x (X_vf.toFun x)
  rw [mfderivReal_neg_5d hF_sm x (X_vf.toFun x), neg_neg]


end Upper3DualityHelpers5D

section Pure3HandleLayer5D

/-- **Complete Pure 3-Handle Layer Package (`Morse3LayerPackage5D`)**:
Constructs `Upper3HandleCobordism5D` on `{x : X // a ≤ F x ∧ F x ≤ b}` together with:
- Upper belt embeddings `hiBelt3`, exterior gradient flow `hiFlow`, and ALL SIX upper axioms of
  `Regular23HandleCobordism5D`,
- Radius-2 attaching tubes `hiTube` on `M_a` matching `hi.attach3` via `modelH3ToDiskCap one_pos`,
- Genuine `AnnularCInfFramedSphere M_a ∅` attaching 2-spheres `attAnn` with bijective `fderiv` and
  exact identity `hiTube p (θ, w) = (attAnn p).extMap (θ.1, (1 / 2) • w.1)`,
- Uniform odd/even wall-trapping bounds on `collarHi` and `H3 p`! -/
structure Morse3LayerPackage5D
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (L a b : ℝ)
    (hreg_a : ∀ x : X, F x = a → ¬ IsCriticalPt 5 F x) where
  hi : Upper3HandleCobordism5D {x : X // a ≤ F x ∧ F x ≤ b}
    {x : X // F x = a} {x : X // F x = b} (CritInStrip5D F a b)
  botEmb_val : ∀ y : {x : X // F x = a}, (hi.botEmb y).1 = y.1
  collarHi_top_val : ∀ x : {x : X // F x = b},
    (hi.collarHiHomeo.symm (x, 1)).1.1 = x.1
  hiBelt3 : CritInStrip5D F a b → ModelBelt3 → {x : X // F x = b}
  continuous_hiBelt3 : ∀ j, Continuous (hiBelt3 j)
  injective_hiBelt3 : ∀ j, Function.Injective (hiBelt3 j)
  disjoint_hiBelt3 : Pairwise (Disjoint on fun j => Set.range (hiBelt3 j))
  locallyFinite_hiBelt3 : LocallyFinite (fun j => Set.range (hiBelt3 j))
  hiBelt3_collar : ∀ (j : CritInStrip5D F a b) (q : ModelBelt3),
    (hi.collarHiHomeo.symm (hiBelt3 j q, 0)).1 = ((hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1
  hiFlow :
    ((⋃ j, (fun q : ModelAttach3 => (hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set {x : X // F x = a}) ≃ₜ
    ((⋃ j, hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set {x : X // F x = b})
  hiFlow_collar : ∀ m, (hi.collarHiHomeo.symm ((hiFlow m).1, 0)).1 = hi.botEmb m.1
  hiFlow_corner : ∀ (j : CritInStrip5D F a b) (q : ModelAttach3) (hB : q.1 ∈ ModelBelt3)
    (hm : (hi.attach3 j q).1 ∈ (⋃ k, (fun r : ModelAttach3 => (hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ),
    (hiFlow ⟨(hi.attach3 j q).1, hm⟩).1 = hiBelt3 j ⟨q.1, hB⟩
  hi_inter_collar_H3 : ∀ (j : CritInStrip5D F a b) (m₁ : {x : X // F x = b}) (s : unitInterval) (q : ModelH3),
    (hi.collarHiHomeo.symm (m₁, s)).1 = ((hi.h3Chart j).symm q).1 →
      ∃ hB : q.1 ∈ ModelBelt3, s = 0 ∧ m₁ = hiBelt3 j ⟨q.1, hB⟩
  hi_inter_bot_collar : ∀ (m : {x : X // F x = a}) (m₁ : {x : X // F x = b}) (s : unitInterval),
    hi.botEmb m = (hi.collarHiHomeo.symm (m₁, s)).1 →
      s = 0 ∧ ∃ hm : m ∈ (⋃ k, (fun r : ModelAttach3 => (hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ,
        m₁ = (hiFlow ⟨m, hm⟩).1
  hi_inter_bot_H3 : ∀ (j : CritInStrip5D F a b) (m : {x : X // F x = a}) (q : ModelH3),
    hi.botEmb m = ((hi.h3Chart j).symm q).1 →
      ∃ hA : q.1 ∈ ModelAttach3, m = (hi.attach3 j ⟨q.1, hA⟩).1
  hiTube : CritInStrip5D F a b → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → {x : X // F x = a}
  continuous_hiTube : ∀ j, Continuous (hiTube j)
  injective_hiTube : ∀ j, Function.Injective (hiTube j)
  disjoint_hiTube : Pairwise (Disjoint on fun j => Set.range (hiTube j))
  locallyFinite_hiTube : LocallyFinite (fun j => Set.range (hiTube j))
  hiAtt_eq_hiTube : ∀ (j : CritInStrip5D F a b) (q : ModelAttach3),
    (hi.attach3 j q).1 = hiTube j
      (⟨(modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1,
        (modelH3ToDiskCap_mem_ModelAttach3 one_pos ⟨q.1, q.2.1⟩).mpr q.2⟩,
       ⟨(modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1, by
        have h1 : ‖(modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 :=
          mem_closedBall_zero_iff.mp (modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.2
        rw [mem_closedBall_zero_iff]; linarith⟩)
  attAnn :
    let _ := regularLevelChartedSpace hF_sm hreg_a
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_a).1
    CritInStrip5D F a b → AnnularCInfFramedSphere {x : X // F x = a} ∅
  hiTube_eq_attAnn :
    let _ := regularLevelChartedSpace hF_sm hreg_a
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_a).1
    ∀ (j : CritInStrip5D F a b) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      hiTube j (θ, w) = (attAnn j).extMap (θ.1, (1 / 2 : ℝ) • w.1)
  attAnn_bijective_fderiv :
    let _ := regularLevelChartedSpace hF_sm hreg_a
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_a).1
    ∀ (j : CritInStrip5D F a b) (θ : SphereS2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((attAnn j).core θ) ∘ annularLocalFramedMap4D (attAnn j) θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))))
  collarHi_spread : ∀ (x : {x : X // F x = b}) (s : unitInterval),
    |r_sm (hi.collarHiHomeo.symm (x, s)).1.1 - r_sm x.1| ≤ 2 * L + 1 / 4
  h3_spread : ∀ (j : CritInStrip5D F a b) (q : ModelH3),
    |r_sm ((hi.h3Chart j).symm q).1.1 - r_sm j.1| ≤ 2 * L + 1 / 4 + 1 / 8

set_option maxHeartbeats 1000000 in
theorem exists_boundedSpread_upper3HandleLayer_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {L : ℝ} (hL : 0 ≤ L)
    (hgap : ∀ k, slabCut k + (2 * L + 1 / 4) ≤ slabCut (k + 1))
    {X_vf : SmoothVectorField 5 X}
    (hspread : ∀ s t, s ≤ t → ∀ γ : ℝ → X, IsPosCollinearCurveBS X_vf.neg γ s t →
      |r_sm (γ t) - r_sm (γ s)| ≤ L)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    (hK_cpt : ∀ B : ℝ, IsCompact {x : X | r_sm x ≤ B ∧ a ≤ F x ∧ F x ≤ b})
    (hX_nn : ∀ w, 0 ≤ X_vf.lieDeriv F w)
    (hX_pos : ∀ w, ¬ IsCriticalPt 5 F w → 0 < X_vf.lieDeriv F w)
    (hcrit_val : ∀ p : X, a ≤ F p → F p ≤ b → IsCriticalPt 5 F p → F p = v)
    (hcrit_wallFree : ∀ p : X, a ≤ F p → F p ≤ b → IsCriticalPt 5 F p →
      ∀ k : ℕ, δ_wall k < |r_sm p - slabCut k|)
    (hcrit_fin : ∀ B : ℝ, {p : X | r_sm p ≤ B ∧ a ≤ F p ∧ F p ≤ b ∧ IsCriticalPt 5 F p}.Finite)
    (hcrit_morse3 : ∀ p : X, a ≤ F p → F p ≤ b → IsCriticalPt 5 F p →
      ∃ φ : OpenPartialHomeomorph X Euc5,
        p ∈ φ.source ∧ φ p = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, F (φ.symm y) = F p + morseQuad 3 5 y) :
    let hreg_a : ∀ x : X, F x = a → ¬ IsCriticalPt 5 F x := fun x hx hc => by
      have hv := hcrit_val x (le_of_eq hx.symm) (hx.symm ▸ hav.le.trans hvb.le) hc
      linarith
    Nonempty (Morse3LayerPackage5D (r_sm := r_sm) hF_sm L a b hreg_a) := by
  classical
  intro hreg_a
  let F' : X → ℝ := fun x => -F x
  have hF'_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F' := hF_sm.neg
  have hK'_cpt (B : ℝ) : IsCompact {x : X | r_sm x ≤ B ∧ -b ≤ F' x ∧ F' x ≤ -a} := by
    convert hK_cpt B using 1
    ext x
    change (_ ∧ -b ≤ -F x ∧ -F x ≤ -a) ↔ (_ ∧ a ≤ F x ∧ F x ≤ b)
    exact and_congr_right fun _ => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have hreg_a' : ∀ x : X, F' x = -a → ¬ IsCriticalPt 5 F' x := fun x hx hc =>
    hreg_a x (by dsimp only [F'] at hx; linarith) ((isCriticalPt_neg_iff_5d hF_sm x).mp hc)
  -- Step 2: Run the unconditional Part 1 index-2 pipeline on `(-F, -X_vf)`!
  obtain ⟨D', hD'⟩ := exists_boundedSpread_adapted_morse2_strip_5d hF'_sm hr_sm
    hslab_mono hslab_unbdd hδ_pos hL hspread
    (a := -b) (v := -v) (b := -a) (by linarith) (by linarith)
    (fun w => by rw [neg_vf_lieDeriv_neg_5d X_vf hF_sm w]; exact hX_nn w)
    (fun w => by
      rw [neg_vf_lieDeriv_neg_5d X_vf hF_sm w, isCriticalPt_neg_iff_5d hF_sm w]
      exact hX_pos w)
    (fun p h1 h2 hc => by
      dsimp only [F']
      have := hcrit_val p (by linarith) (by linarith) ((isCriticalPt_neg_iff_5d hF_sm p).mp hc)
      linarith)
    (fun p h1 h2 hc k =>
      hcrit_wallFree p (by linarith) (by linarith) ((isCriticalPt_neg_iff_5d hF_sm p).mp hc) k)
    (fun k => (hcrit_fin k).subset fun p hp =>
      ⟨hp.1, by linarith [hp.2.2.1], by linarith [hp.2.1], (isCriticalPt_neg_iff_5d hF_sm p).mp hp.2.2.2⟩)
    (fun p h1 h2 hc => by
      obtain ⟨φ, hp_src, hφp, hφ_sm, hφs_sm, hφ_quad⟩ :=
        hcrit_morse3 p (by linarith) (by linarith) ((isCriticalPt_neg_iff_5d hF_sm p).mp hc)
      refine ⟨φ.transHomeomorph swapEuc23.toHomeomorph, hp_src, ?_, ?_, ?_, ?_⟩
      · change swapEuc23 (φ p) = 0; rw [hφp, map_zero]
      · exact swapEuc23.contDiff.contMDiff.comp_contMDiffOn hφ_sm
      · exact hφs_sm.comp swapEuc23.symm.contDiff.contMDiff.contMDiffOn (fun _ hy => hy)
      · intro y hy
        dsimp only [F']
        change -(F (φ.symm (swapEuc23.symm y))) = -F p + morseQuad 2 5 y
        rw [hφ_quad (swapEuc23.symm y) hy]
        have hmq := morseQuad_2_swapEuc23 (swapEuc23.symm y)
        rw [swapEuc23.apply_symm_apply] at hmq
        linarith)
  obtain ⟨O'⟩ := exists_boundedSpread_morse_obstacle_flow_5d hF'_sm hr_sm.continuous
    hslab_mono hslab_unbdd hδ_pos hK'_cpt D' (by simpa only [hD'] using hgap)
  obtain ⟨T'⟩ := exists_morse2_trajectories_data_5d hF'_sm hr_sm hslab_mono hslab_unbdd hδ_pos
    (by linarith) (by linarith) hreg_a' D' O'
  obtain ⟨P'⟩ := exists_lower2HandleLayer_of_morse2Trajectories_5d hF'_sm hr_sm hslab_mono hslab_unbdd
    hδ_pos (by linarith) (by linarith) (fun k => hK'_cpt (slabCut k)) D' O' T'
  -- Step 3: Canonical identifications between `F`-spaces and `F'`-spaces!
  let W_ab := {x : X // a ≤ F x ∧ F x ≤ b}
  let W_ab' := {x : X // -b ≤ F' x ∧ F' x ≤ -a}
  let M_a := {x : X // F x = a}
  let M_b := {x : X // F x = b}
  let M_a' := {x : X // F' x = -a}
  let M_b' := {x : X // F' x = -b}
  let eW : W_ab' ≃ₜ W_ab :=
    { toFun := fun x => ⟨x.1, by have h := x.2.2; dsimp only [F'] at h; linarith,
        by have h := x.2.1; dsimp only [F'] at h; linarith⟩
      invFun := fun x => ⟨x.1, by dsimp only [F']; linarith [x.2.2], by dsimp only [F']; linarith [x.2.1]⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk (fun x => ⟨by have h := x.2.2; dsimp only [F'] at h; linarith,
        by have h := x.2.1; dsimp only [F'] at h; linarith⟩)
      continuous_invFun := continuous_subtype_val.subtype_mk (fun x => ⟨by dsimp only [F']; linarith [x.2.2],
        by dsimp only [F']; linarith [x.2.1]⟩) }
  let eA : M_a' ≃ₜ M_a :=
    { toFun := fun x => ⟨x.1, by have h := x.2; dsimp only [F'] at h; linarith⟩
      invFun := fun x => ⟨x.1, by dsimp only [F']; linarith [x.2]⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk (fun x => by have h := x.2; dsimp only [F'] at h; linarith)
      continuous_invFun := continuous_subtype_val.subtype_mk (fun x => by dsimp only [F']; linarith [x.2]) }
  let eB : M_b' ≃ₜ M_b :=
    { toFun := fun x => ⟨x.1, by have h := x.2; dsimp only [F'] at h; linarith⟩
      invFun := fun x => ⟨x.1, by dsimp only [F']; linarith [x.2]⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk (fun x => by have h := x.2; dsimp only [F'] at h; linarith)
      continuous_invFun := continuous_subtype_val.subtype_mk (fun x => by dsimp only [F']; linarith [x.2]) }
  let eCrit : CritInStrip5D F a b ≃ CritInStrip5D F' (-b) (-a) :=
    { toFun := fun p => ⟨p.1, by dsimp only [F']; linarith [p.2.2.1], by dsimp only [F']; linarith [p.2.1],
        (isCriticalPt_neg_iff_5d hF_sm p.1).mpr p.2.2.2⟩
      invFun := fun p => ⟨p.1, by have h := p.2.2.1; dsimp only [F'] at h; linarith,
        by have h := p.2.1; dsimp only [F'] at h; linarith,
        (isCriticalPt_neg_iff_5d hF_sm p.1).mp p.2.2.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  -- Step 4: Construct `Upper3HandleCobordism5D` and verify ALL fields!
  let collarHi : Set W_ab := eW '' P'.lo.collarLo
  let eColSet : collarHi ≃ₜ P'.lo.collarLo :=
    { toFun := fun x => ⟨eW.symm x.1, by rcases x.2 with ⟨y, hy, hEq⟩; rwa [← hEq, eW.symm_apply_apply]⟩
      invFun := fun y => ⟨eW y.1, ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x => Subtype.ext (eW.apply_symm_apply x.1)
      right_inv := fun y => Subtype.ext (eW.symm_apply_apply y.1)
      continuous_toFun := (eW.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun x => by dsimp only [Function.comp_apply]; rcases x.2 with ⟨y, hy, hEq⟩; rwa [← hEq, eW.symm_apply_apply])
      continuous_invFun := (eW.continuous.comp continuous_subtype_val).subtype_mk (fun y => ⟨y.1, y.2, rfl⟩) }
  let collarHiHomeo : collarHi ≃ₜ (M_b × unitInterval) :=
    (eColSet.trans P'.lo.collarLoHomeo).trans (eB.prodCongr collarLoToUnitInterval)
  let H3 : CritInStrip5D F a b → Set W_ab := fun j => eW '' P'.lo.H2 (eCrit j)
  let eH3Set : ∀ j, H3 j ≃ₜ P'.lo.H2 (eCrit j) := fun j =>
    { toFun := fun x => ⟨eW.symm x.1, by rcases x.2 with ⟨y, hy, hEq⟩; rwa [← hEq, eW.symm_apply_apply]⟩
      invFun := fun y => ⟨eW y.1, ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x => Subtype.ext (eW.apply_symm_apply x.1)
      right_inv := fun y => Subtype.ext (eW.symm_apply_apply y.1)
      continuous_toFun := (eW.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun x => by dsimp only [Function.comp_apply]; rcases x.2 with ⟨y, hy, hEq⟩; rwa [← hEq, eW.symm_apply_apply])
      continuous_invFun := (eW.continuous.comp continuous_subtype_val).subtype_mk (fun y => ⟨y.1, y.2, rfl⟩) }
  let h3Chart : ∀ j, H3 j ≃ₜ ModelH3 := fun j =>
    ((eH3Set j).trans (P'.lo.h2Chart (eCrit j))).trans modelH2EquivModelH3
  -- Attaching tubes `C j ⊆ M_a` via `eA ∘ T'.belt2Map (eCrit j) ∘ modelBelt2EquivModelAttach3.symm`!
  let attach3Map : CritInStrip5D F a b → ModelAttach3 → M_a := fun j q =>
    eA (T'.belt2Map (eCrit j) (modelBelt2EquivModelAttach3.symm q))
  have hattach3_cont : ∀ j, Continuous (attach3Map j) := fun j => by
    have hbelt_cont : Continuous (T'.belt2Map (eCrit j)) := by
      rw [← P'.belt2_eq]; exact P'.lo.continuous_belt2 (eCrit j)
    exact eA.continuous.comp (hbelt_cont.comp modelBelt2EquivModelAttach3.symm.continuous)
  have hattach3_inj : ∀ j, Function.Injective (attach3Map j) := fun j q₁ q₂ hEq => by
    have h1 := eA.injective hEq
    rw [T'.belt2Map_eq_loTube, T'.belt2Map_eq_loTube] at h1
    have h2 := T'.injective_loTube (eCrit j) h1
    have hfst : (modelH2ToDiskCap one_pos ⟨(modelBelt2EquivModelAttach3.symm q₁).1,
        (modelBelt2EquivModelAttach3.symm q₁).2.1⟩).1.1 =
        (modelH2ToDiskCap one_pos ⟨(modelBelt2EquivModelAttach3.symm q₂).1,
        (modelBelt2EquivModelAttach3.symm q₂).2.1⟩).1.1 := congrArg (fun p => p.1.1) h2
    have hsnd : (modelH2ToDiskCap one_pos ⟨(modelBelt2EquivModelAttach3.symm q₁).1,
        (modelBelt2EquivModelAttach3.symm q₁).2.1⟩).2.1 =
        (modelH2ToDiskCap one_pos ⟨(modelBelt2EquivModelAttach3.symm q₂).1,
        (modelBelt2EquivModelAttach3.symm q₂).2.1⟩).2.1 := congrArg (fun p => p.2.1) h2
    have hcap : modelH2ToDiskCap one_pos ⟨(modelBelt2EquivModelAttach3.symm q₁).1,
        (modelBelt2EquivModelAttach3.symm q₁).2.1⟩ =
        modelH2ToDiskCap one_pos ⟨(modelBelt2EquivModelAttach3.symm q₂).1,
        (modelBelt2EquivModelAttach3.symm q₂).2.1⟩ :=
      Prod.ext (Subtype.ext hfst) (Subtype.ext hsnd)
    have hH2 := (modelH2ToDiskCap one_pos).injective hcap
    exact modelBelt2EquivModelAttach3.symm.injective (Subtype.ext (congrArg (Subtype.val : ModelH2 → _) hH2))
  have hModelAttach3_cpt : CompactSpace ModelAttach3 := by
    have hcl : IsClosed {q : ModelH3 | q.1 ∈ ModelAttach3} := by
      have hEq : {q : ModelH3 | q.1 ∈ ModelAttach3} =
          (fun q : ModelH3 => (modelH3ToDiskCap one_pos q).1.1) ⁻¹' unitSphere 3 := by
        ext q; exact (modelH3ToDiskCap_mem_ModelAttach3 one_pos q).symm
      rw [hEq]
      exact Metric.isClosed_sphere.preimage
        (continuous_subtype_val.comp (continuous_fst.comp (modelH3ToDiskCap one_pos).continuous))
    have : CompactSpace (unitDisk 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) 1)
    have : CompactSpace (unitDisk 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have : CompactSpace ModelH3 := (modelH3ToDiskCap one_pos).symm.compactSpace
    have : CompactSpace {q : ModelH3 | q.1 ∈ ModelAttach3} := isCompact_iff_compactSpace.mp hcl.isCompact
    let eSub : ModelAttach3 ≃ₜ {q : ModelH3 | q.1 ∈ ModelAttach3} :=
      { toFun := fun q => ⟨⟨q.1, q.2.1⟩, q.2⟩
        invFun := fun q => ⟨q.1.1, q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    exact eSub.symm.compactSpace
  have hattach3_emb : ∀ j, Topology.IsClosedEmbedding (attach3Map j) := fun j =>
    (hattach3_cont j).isClosedEmbedding (hattach3_inj j)
  let C_set : CritInStrip5D F a b → Set M_a := fun j => Set.range (attach3Map j)
  let attach3 : ∀ j, ModelAttach3 ≃ₜ C_set j := fun j => (hattach3_emb j).isEmbedding.toHomeomorph
  have hC_disj : Pairwise (Disjoint on C_set) := fun j₁ j₂ hne => by
    change Disjoint (C_set j₁) (C_set j₂)
    rw [Set.disjoint_left]
    rintro m ⟨q₁, rfl⟩ ⟨q₂, hEq⟩
    have h1 := eA.injective hEq
    rw [T'.belt2Map_eq_loTube, T'.belt2Map_eq_loTube] at h1
    exact Set.disjoint_left.mp (T'.disjoint_loTube (eCrit.injective.ne hne)) ⟨_, rfl⟩ ⟨_, h1⟩
  have hC_lf : LocallyFinite C_set := fun m => by
    obtain ⟨U, hU_nhds, hU_fin⟩ := T'.locallyFinite_loTube (eA.symm m)
    refine ⟨eA.symm ⁻¹' U, eA.symm.continuous.continuousAt.preimage_mem_nhds hU_nhds,
      (hU_fin.preimage eCrit.injective.injOn).subset fun j hj => ?_⟩
    rcases hj with ⟨x, ⟨q, rfl⟩, hxU⟩
    refine ⟨T'.belt2Map (eCrit j) (modelBelt2EquivModelAttach3.symm q), ?_, ?_⟩
    · rw [T'.belt2Map_eq_loTube]; exact ⟨_, rfl⟩
    · simpa [attach3Map] using hxU
  let botEmb : M_a → W_ab := fun y => eW (P'.lo.topEmb (eA.symm y))
  let hhi : Upper3HandleCobordism5D W_ab M_a M_b (CritInStrip5D F a b) :=
    { collarHi := collarHi
      isClosed_collarHi := eW.isClosedMap _ P'.lo.isClosed_collarLo
      collarHiHomeo := collarHiHomeo
      H3 := H3
      isClosed_H3 := fun j => eW.isClosedMap _ (P'.lo.isClosed_H2 (eCrit j))
      disjoint_H3 := fun j₁ j₂ hne =>
        Set.disjoint_image_of_injective eW.injective (P'.lo.disjoint_H2 (eCrit.injective.ne hne))
      locallyFinite_H3 := fun w => by
        obtain ⟨U, hU_nhds, hU_fin⟩ := P'.lo.locallyFinite_H2 (eW.symm w)
        refine ⟨eW.symm ⁻¹' U, eW.symm.continuous.continuousAt.preimage_mem_nhds hU_nhds,
          (hU_fin.preimage eCrit.injective.injOn).subset fun j hj => ?_⟩
        rcases hj with ⟨z, ⟨z', hz', rfl⟩, hzU⟩
        exact ⟨z', hz', by simpa using hzU⟩
      h3Chart := h3Chart
      cover_hi := by
        ext w; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
        have hmem : eW.symm w ∈ P'.lo.collarLo ∪ ⋃ p, P'.lo.H2 p := P'.lo.cover_lo.symm ▸ Set.mem_univ _
        rcases hmem with hcol | hH
        · exact Or.inl ⟨eW.symm w, hcol, eW.apply_symm_apply w⟩
        · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hH
          exact Or.inr ⟨eCrit.symm p, eW.symm w, by rwa [eCrit.apply_symm_apply], eW.apply_symm_apply w⟩
      C := C_set
      isClosed_C := fun j => (hattach3_emb j).isClosed_range
      disjoint_C := hC_disj
      locallyFinite_C := hC_lf
      attach3 := attach3
      botEmb := botEmb
      continuous_botEmb := eW.continuous.comp (P'.lo.continuous_topEmb.comp eA.symm.continuous)
      botEmb_attach3 := fun j q => by
        change eW (P'.lo.topEmb (eA.symm (eA (T'.belt2Map (eCrit j) (modelBelt2EquivModelAttach3.symm q))))) =
          eW ((P'.lo.h2Chart (eCrit j)).symm (modelH2EquivModelH3.symm ⟨q.1, q.2.1⟩)).1
        rw [eA.symm_apply_apply, ← P'.belt2_eq]
        exact congrArg eW (P'.lo.topEmb_belt2 (eCrit j) (modelBelt2EquivModelAttach3.symm q)) }
  -- Step 5: Upper belt embeddings `hiBelt3`, exterior flow `hiFlow`, radius-2 tubes `hiTube`, and `attAnn`!
  let hiBelt3 : CritInStrip5D F a b → ModelBelt3 → M_b := fun j q =>
    eB (T'.attach2Map (eCrit j) (modelA2EquivModelBelt3.symm q))
  have hhiBelt3_cont : ∀ j, Continuous (hiBelt3 j) := fun j =>
    eB.continuous.comp ((T'.continuous_attach2Map (eCrit j)).comp modelA2EquivModelBelt3.symm.continuous)
  have hhiBelt3_inj : ∀ j, Function.Injective (hiBelt3 j) := fun j q₁ q₂ hEq =>
    modelA2EquivModelBelt3.symm.injective (T'.injective_attach2Map (eCrit j) (eB.injective hEq))
  have hhiBelt3_disj : Pairwise (Disjoint on fun j => Set.range (hiBelt3 j)) := fun j₁ j₂ hne => by
    change Disjoint (Set.range (hiBelt3 j₁)) (Set.range (hiBelt3 j₂))
    rw [Set.disjoint_left]
    rintro m ⟨q₁, rfl⟩ ⟨q₂, hEq⟩
    exact Set.disjoint_left.mp (T'.disjoint_attach2Map (eCrit.injective.ne hne)) ⟨_, rfl⟩ ⟨_, eB.injective hEq⟩
  have hhiBelt3_lf : LocallyFinite (fun j => Set.range (hiBelt3 j)) := fun m => by
    obtain ⟨U, hU_nhds, hU_fin⟩ := T'.locallyFinite_attach2Map (eB.symm m)
    refine ⟨eB.symm ⁻¹' U, eB.symm.continuous.continuousAt.preimage_mem_nhds hU_nhds,
      (hU_fin.preimage eCrit.injective.injOn).subset fun j hj => ?_⟩
    rcases hj with ⟨x, ⟨q, rfl⟩, hxU⟩
    exact ⟨T'.attach2Map (eCrit j) (modelA2EquivModelBelt3.symm q), ⟨_, rfl⟩, by simpa [hiBelt3] using hxU⟩
  -- Equivalence of exterior domains for `hiFlow`:
  have hDomAtt3_iff : ∀ m : M_a,
      m ∈ ((⋃ j, (fun q : ModelAttach3 => (hhi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_a) ↔
      eA.symm m ∈ ((⋃ p, T'.belt2Map p '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_a') := fun m => by
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hnotB3, hEq⟩
      refine ⟨eCrit j, modelBelt2EquivModelAttach3.symm q, ?_, ?_⟩
      · intro hA2
        exact hnotB3 ((modelH2EquivModelH3_symm_mem_ModelA2 ⟨q.1, q.2.1⟩).mp hA2)
      · change T'.belt2Map (eCrit j) (modelBelt2EquivModelAttach3.symm q) = eA.symm m
        rw [← hEq]; exact (eA.symm_apply_apply _).symm
    · rintro ⟨p, q, hnotA2, hEq⟩
      refine ⟨eCrit.symm p, modelBelt2EquivModelAttach3 q, ?_, ?_⟩
      · intro hB3
        exact hnotA2 ((modelH2EquivModelH3_mem_ModelBelt3 ⟨q.1, q.2.1⟩).mp hB3)
      · change eA (T'.belt2Map (eCrit (eCrit.symm p))
          (modelBelt2EquivModelAttach3.symm (modelBelt2EquivModelAttach3 q))) = m
        rw [eCrit.apply_symm_apply, modelBelt2EquivModelAttach3.symm_apply_apply, hEq, eA.apply_symm_apply]
  have hDomBelt3_iff : ∀ m : M_b,
      m ∈ ((⋃ j, hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M_b) ↔
      eB.symm m ∈ ((⋃ p, T'.attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M_b') := fun m => by
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hnotA3, hEq⟩
      refine ⟨eCrit j, modelA2EquivModelBelt3.symm q, ?_, ?_⟩
      · intro hB2
        exact hnotA3 ((modelH2EquivModelH3_symm_mem_ModelBelt2 ⟨q.1, q.2.1⟩).mp hB2)
      · change T'.attach2Map (eCrit j) (modelA2EquivModelBelt3.symm q) = eB.symm m
        rw [← hEq]; exact (eB.symm_apply_apply _).symm
    · rintro ⟨p, q, hnotB2, hEq⟩
      refine ⟨eCrit.symm p, modelA2EquivModelBelt3 q, ?_, ?_⟩
      · intro hA3
        exact hnotB2 ((modelH2EquivModelH3_mem_ModelAttach3 ⟨q.1, q.2.1⟩).mp hA3)
      · change eB (T'.attach2Map (eCrit (eCrit.symm p))
          (modelA2EquivModelBelt3.symm (modelA2EquivModelBelt3 q))) = m
        rw [eCrit.apply_symm_apply, modelA2EquivModelBelt3.symm_apply_apply, hEq, eB.apply_symm_apply]
  let eDomA : ((⋃ j, (fun q : ModelAttach3 => (hhi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_a) ≃ₜ
      ((⋃ p, T'.belt2Map p '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_a') :=
    { toFun := fun m => ⟨eA.symm m.1, (hDomAtt3_iff m.1).mp m.2⟩
      invFun := fun m => ⟨eA m.1, (hDomAtt3_iff (eA m.1)).mpr (by rw [eA.symm_apply_apply]; exact m.2)⟩
      left_inv := fun m => Subtype.ext (eA.apply_symm_apply m.1)
      right_inv := fun m => Subtype.ext (eA.symm_apply_apply m.1)
      continuous_toFun := (eA.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (eA.continuous.comp continuous_subtype_val).subtype_mk _ }
  let eDomB : ((⋃ p, T'.attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M_b') ≃ₜ
      ((⋃ j, hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M_b) :=
    { toFun := fun m => ⟨eB m.1, (hDomBelt3_iff (eB m.1)).mpr (by rw [eB.symm_apply_apply]; exact m.2)⟩
      invFun := fun m => ⟨eB.symm m.1, (hDomBelt3_iff m.1).mp m.2⟩
      left_inv := fun m => Subtype.ext (eB.symm_apply_apply m.1)
      right_inv := fun m => Subtype.ext (eB.apply_symm_apply m.1)
      continuous_toFun := (eB.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (eB.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let hiFlow := (eDomA.trans T'.loFlow.symm).trans eDomB
  -- Radius-2 attaching tubes `hiTube` on `M_a`:
  let hiTube : CritInStrip5D F a b → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_a :=
    fun j p => eA (T'.loTube (eCrit j) (p.2, p.1))
  -- Smooth `C^∞` diffeomorphism `eA : M_a' ≃ M_a` for transporting `T'.beltAnn` → `attAnn`!
  let _ : ChartedSpace Euc4 M_a := regularLevelChartedSpace hF_sm hreg_a
  let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ M_a := (regular_level_is_smooth_4manifold hF_sm hreg_a).1
  let _ : ChartedSpace Euc4 M_a' := regularLevelChartedSpace hF'_sm hreg_a'
  let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ M_a' := (regular_level_is_smooth_4manifold hF'_sm hreg_a').1
  have heA_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ eA := fun x =>
    contMDiffAt_regularLevel_subtype_mk hF_sm hreg_a
      ((regular_level_is_smooth_4manifold hF'_sm hreg_a').2 x)
  have heA_symm_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ eA.symm := fun x =>
    contMDiffAt_regularLevel_subtype_mk hF'_sm hreg_a'
      ((regular_level_is_smooth_4manifold hF_sm hreg_a).2 x)
  let attAnn : CritInStrip5D F a b → AnnularCInfFramedSphere M_a ∅ := fun j =>
    (T'.beltAnn (eCrit j)).compDiffeo eA heA_sm
  -- Helper for evaluating `hhi.collarHiHomeo.symm`:
  have hcolHi_symm_val : ∀ (m₁ : M_b) (s : unitInterval),
      (hhi.collarHiHomeo.symm (m₁, s)).1 =
        eW (P'.lo.collarLoHomeo.symm (eB.symm m₁, collarLoToUnitInterval.symm s)).1 := fun _ _ => rfl
  have hh3Chart_symm_val : ∀ (j : CritInStrip5D F a b) (q : ModelH3),
      ((hhi.h3Chart j).symm q).1 =
        eW ((P'.lo.h2Chart (eCrit j)).symm (modelH2EquivModelH3.symm q)).1 := fun _ _ => rfl
  -- Step 6: Assemble `Morse3LayerPackage5D`!
  refine ⟨{
    hi := hhi
    botEmb_val := fun y => P'.topEmb_val (eA.symm y)
    collarHi_top_val := fun x => by
      change (P'.lo.collarLoHomeo.symm (eB.symm x, collarLoToUnitInterval.symm 1)).1.1 = x.1
      rw [collarLoToUnitInterval_symm_one]
      exact P'.collarLo_bot_val (eB.symm x)
    hiBelt3 := hiBelt3
    continuous_hiBelt3 := hhiBelt3_cont
    injective_hiBelt3 := hhiBelt3_inj
    disjoint_hiBelt3 := hhiBelt3_disj
    locallyFinite_hiBelt3 := hhiBelt3_lf
    hiBelt3_collar := fun j q => by
      rw [hcolHi_symm_val, hh3Chart_symm_val, collarLoToUnitInterval_symm_zero]
      apply congrArg eW
      have h1 : eB.symm (hiBelt3 j q) = (P'.lo.attach2 (eCrit j) (modelA2EquivModelBelt3.symm q)).1 := by
        rw [P'.attach2_val]; exact eB.symm_apply_apply _
      rw [h1]
      exact (P'.lo.h2_attach_eq (eCrit j) (modelA2EquivModelBelt3.symm q)).symm
    hiFlow := hiFlow
    hiFlow_collar := fun m => by
      rw [hcolHi_symm_val, collarLoToUnitInterval_symm_zero]
      apply congrArg eW
      have h1 : eB.symm (hiFlow m).1 = (T'.loFlow.symm (eDomA m)).1 := eB.symm_apply_apply _
      rw [h1]
      have h2 := P'.loFlow_collar (T'.loFlow.symm (eDomA m))
      rw [T'.loFlow.apply_symm_apply] at h2
      exact h2.symm
    hiFlow_corner := fun j q hB hm => by
      change eB (T'.loFlow.symm (eDomA ⟨attach3Map j q, hm⟩)).1 = hiBelt3 j ⟨q.1, hB⟩
      apply congrArg eB
      let q' : ModelA2 := modelA2EquivModelBelt3.symm ⟨q.1, hB⟩
      have hq'_B2 : q'.1 ∈ ModelBelt2 := (modelH2EquivModelH3_symm_mem_ModelBelt2 ⟨q.1, q.2.1⟩).mpr q.2
      have hAtt_dom : T'.attach2Map (eCrit j) q' ∈
          ((⋃ p, T'.attach2Map p '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ : Set M_b') := by
        rintro hmem
        obtain ⟨p', r', hnotB2, hEq'⟩ := Set.mem_iUnion.mp hmem
        have hp' : p' = eCrit j := by
          by_contra hne
          exact Set.disjoint_left.mp (T'.disjoint_attach2Map hne) ⟨r', rfl⟩ ⟨q', hEq'.symm⟩
        subst hp'
        have hrr' : r' = q' := T'.injective_attach2Map (eCrit j) hEq'
        exact hnotB2 (hrr' ▸ hq'_B2)
      have hcor := T'.loFlow_corner (eCrit j) q' hq'_B2 hAtt_dom
      have heq_dom : eDomA ⟨attach3Map j q, hm⟩ = T'.loFlow ⟨T'.attach2Map (eCrit j) q', hAtt_dom⟩ := by
        apply Subtype.ext
        rw [hcor]
        change eA.symm (eA (T'.belt2Map (eCrit j) (modelBelt2EquivModelAttach3.symm q))) =
          T'.belt2Map (eCrit j) ⟨q'.1, hq'_B2⟩
        rw [eA.symm_apply_apply]
        rfl
      rw [heq_dom, T'.loFlow.symm_apply_apply]
    hi_inter_collar_H3 := fun j m₁ s q hEq => by
      rw [hcolHi_symm_val, hh3Chart_symm_val] at hEq
      have hEq' := eW.injective hEq
      obtain ⟨hA2, ht_eq, hm_eq⟩ :=
        P'.lo_inter_collar_H2 (eCrit j) (eB.symm m₁) (collarLoToUnitInterval.symm s)
          (modelH2EquivModelH3.symm q) hEq'
      have hB3 : q.1 ∈ ModelBelt3 := (modelH2EquivModelH3_symm_mem_ModelA2 q).mp hA2
      have hs0 : s = 0 := by
        have h1 := (collarLoToUnitInterval_eq_zero_iff (collarLoToUnitInterval.symm s)).mpr ht_eq
        rwa [collarLoToUnitInterval.apply_symm_apply] at h1
      refine ⟨hB3, hs0, ?_⟩
      rw [P'.attach2_val] at hm_eq
      have hm_eq' : m₁ = eB (T'.attach2Map (eCrit j) ⟨(modelH2EquivModelH3.symm q).1, hA2⟩) := by
        rw [← hm_eq, eB.apply_symm_apply]
      exact hm_eq'
    hi_inter_bot_collar := fun m m₁ s hEq => by
      rw [hcolHi_symm_val] at hEq
      have hEq' := (eW.injective hEq).symm
      obtain ⟨ht_eq, hm₁_dom, hm_eq⟩ :=
        P'.lo_inter_top_collar (eB.symm m₁) (collarLoToUnitInterval.symm s) (eA.symm m) hEq'
      have hs0 : s = 0 := by
        have h1 := (collarLoToUnitInterval_eq_zero_iff (collarLoToUnitInterval.symm s)).mpr ht_eq
        rwa [collarLoToUnitInterval.apply_symm_apply] at h1
      have hm_dom : m ∈ ((⋃ k, (fun r : ModelAttach3 => (hhi.attach3 k r).1) ''
          {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ : Set M_a) :=
        (hDomAtt3_iff m).mpr (hm_eq ▸ (T'.loFlow ⟨eB.symm m₁, hm₁_dom⟩).2)
      refine ⟨hs0, hm_dom, ?_⟩
      change m₁ = eB (T'.loFlow.symm (eDomA ⟨m, hm_dom⟩)).1
      have heq_sub : eDomA ⟨m, hm_dom⟩ = T'.loFlow ⟨eB.symm m₁, hm₁_dom⟩ := Subtype.ext hm_eq
      rw [heq_sub, T'.loFlow.symm_apply_apply, eB.apply_symm_apply]
    hi_inter_bot_H3 := fun j m q hEq => by
      rw [hh3Chart_symm_val] at hEq
      have hEq' := eW.injective hEq
      obtain ⟨hB2, hm_eq⟩ := P'.lo_inter_top_H2 (eCrit j) (eA.symm m) (modelH2EquivModelH3.symm q) hEq'
      have hA3 : q.1 ∈ ModelAttach3 := (modelH2EquivModelH3_symm_mem_ModelBelt2 q).mp hB2
      refine ⟨hA3, ?_⟩
      rw [P'.belt2_eq] at hm_eq
      change m = eA (T'.belt2Map (eCrit j) (modelBelt2EquivModelAttach3.symm ⟨q.1, hA3⟩))
      rw [← eA.apply_symm_apply m]
      exact congrArg eA hm_eq
    hiTube := hiTube
    continuous_hiTube := fun j =>
      eA.continuous.comp ((T'.continuous_loTube (eCrit j)).comp continuous_swap)
    injective_hiTube := fun j p₁ p₂ hEq => by
      have h1 := T'.injective_loTube (eCrit j) (eA.injective hEq)
      exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
    disjoint_hiTube := fun j₁ j₂ hne => by
      change Disjoint (Set.range (hiTube j₁)) (Set.range (hiTube j₂))
      rw [Set.disjoint_left]
      rintro m ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
      exact Set.disjoint_left.mp (T'.disjoint_loTube (eCrit.injective.ne hne))
        ⟨(p₁.2, p₁.1), rfl⟩ ⟨(p₂.2, p₂.1), eA.injective hEq⟩
    locallyFinite_hiTube := fun m => by
      obtain ⟨U, hU_nhds, hU_fin⟩ := T'.locallyFinite_loTube (eA.symm m)
      refine ⟨eA.symm ⁻¹' U, eA.symm.continuous.continuousAt.preimage_mem_nhds hU_nhds,
        (hU_fin.preimage eCrit.injective.injOn).subset fun j hj => ?_⟩
      rcases hj with ⟨x, ⟨p, rfl⟩, hxU⟩
      exact ⟨T'.loTube (eCrit j) (p.2, p.1), ⟨(p.2, p.1), rfl⟩, by simpa [hiTube] using hxU⟩
    hiAtt_eq_hiTube := fun j q => by
      change eA (T'.belt2Map (eCrit j) (modelBelt2EquivModelAttach3.symm q)) = _
      rw [T'.belt2Map_eq_loTube]
      dsimp only [hiTube]
      apply congrArg (fun p => eA (T'.loTube (eCrit j) p))
      have hswap := modelH2ToDiskCap_modelH2EquivModelH3_symm ⟨q.1, q.2.1⟩
      have h1 : (modelH2ToDiskCap one_pos ⟨(modelBelt2EquivModelAttach3.symm q).1,
          (modelBelt2EquivModelAttach3.symm q).2.1⟩).1.1 =
          (modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1 :=
        congrArg (fun z => z.1.1) hswap
      have h2 : (modelH2ToDiskCap one_pos ⟨(modelBelt2EquivModelAttach3.symm q).1,
          (modelBelt2EquivModelAttach3.symm q).2.1⟩).2.1 =
          (modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1 :=
        congrArg (fun z => z.2.1) hswap
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    attAnn := attAnn
    hiTube_eq_attAnn := fun j θ w => by
      change eA (T'.loTube (eCrit j) (w, θ)) = eA ((T'.beltAnn (eCrit j)).extMap (θ.1, (1 / 2 : ℝ) • w.1))
      exact congrArg eA (T'.loTube_eq_beltAnn (eCrit j) w θ)
    attAnn_bijective_fderiv := fun j θ =>
      (T'.beltAnn (eCrit j)).compDiffeo_bijective_fderiv eA heA_sm heA_symm_sm θ
        (T'.beltAnn_bijective_fderiv (eCrit j) θ)
    collarHi_spread := fun x t => by
      rw [← hD']
      exact P'.collarLo_spread (eB.symm x) (collarLoToUnitInterval.symm t)
    h3_spread := fun j q => by
      rw [← hD']
      exact P'.h2_spread (eCrit j) (modelH2EquivModelH3.symm q) }⟩

end Pure3HandleLayer5D

end Poincare4DModern.Outer.BoundedSpreadAssembly

#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.rExt
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.FExt
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.rExt_iotaInt
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.FExt_iotaInt
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.contMDiff_rExt_and_FExt
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.cappedCylinderEquivExtStrip
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.cappedCylinderEquivExtStrip_F_and_r
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.extBotLevelEquiv
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.extTopLevelEquiv
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.extInteriorLevelEquiv
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.extInteriorLevelEquiv_contMDiff
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.isCompact_ext_sublevel
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.BoundedSpreadObstacleFlow5D
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.exists_boundedSpread_obstacle_avoiding_flow_5d

#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.AdaptedMorse2StripData5D
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.AdaptedMorse2StripData5D.ε_le_R
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.AdaptedMorse2StripData5D.BR_sub_int_strip

#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.exists_boundedSpread_adapted_morse2_strip_5d

#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.AdaptedMorse2StripData5D.lieDeriv_eq_two_norm_sq
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.obsSet
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.clObsSet
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.obsSet_subset_clObsSet
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.sqrt_eps_div_four_lt_half_R
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.isOpen_obsSet
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.locallyFinite_BR
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.isClosed_clObsSet
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.crit_mem_obsSet
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.ObstacleAvoidingFlow5D
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.exists_boundedSpread_morse_obstacle_flow_5d
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.ObstacleAvoidingFlow5D.morse23_exact_on_segment

#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.FExt_critical_points
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.verticalExtVF_zero_radius_and_pos_height
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.exists_buffered_radius_cuts
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.exists_extended_capped_ascent_field_5d
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.Morse2TrajectoriesData5D
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.exists_morse2_trajectories_data_5d
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.Morse2LayerPackage5D
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.exists_lower2HandleLayer_of_morse2Trajectories_5d
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.Morse3LayerPackage5D
#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.exists_boundedSpread_upper3HandleLayer_5d

